use std::collections::{HashMap, HashSet};

use forkline_base::{Span, Symbol, SymbolInterner};
use forkline_hir::{Dir, EnumLit, PackageHir, PortMode, SubprogKind};

use crate::types::{ArrayBound, ParamSig, SubprogId, SubprogSig, TypeArena, TypeId, TypeKind};

/// Declaration class of an object in lexical/package scope (used for port-mode and writability checks).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ObjectKind {
    Signal,
    Port(PortMode),
    Variable,
    Constant,
    Generic,
    LoopParam,
    File,
    Alias,
}

/// Pre-populated IEEE 1076-2008 builtin type IDs for fast compiler access.
#[derive(Copy, Clone, Debug)]
pub struct BuiltinTypes {
    pub error: TypeId,
    pub universal_int: TypeId,
    pub universal_real: TypeId,
    pub boolean: TypeId,
    pub bit: TypeId,
    pub character: TypeId,
    pub severity_level: TypeId,
    pub integer: TypeId,
    pub natural: TypeId,
    pub positive: TypeId,
    pub real: TypeId,
    pub time: TypeId,
    pub delay_length: TypeId,
    pub string: TypeId,
    pub bit_vector: TypeId,
    pub std_ulogic: TypeId,
    pub std_logic: TypeId,
    pub std_ulogic_vector: TypeId,
    pub std_logic_vector: TypeId,
    pub unsigned: TypeId,
    pub signed: TypeId,
    pub line: TypeId,
    pub text: TypeId,
    pub file_open_kind: TypeId,
    pub file_open_status: TypeId,
}

/// A compiled package symbol table (either builtin std/ieee or user-defined).
#[derive(Clone, Debug, Default)]
pub struct PackageScope {
    pub types: HashMap<Symbol, TypeId>,
    pub objects: HashMap<Symbol, TypeId>,
    pub object_kinds: HashMap<Symbol, ObjectKind>,
    /// Subprogram formal signal parameters in this region (IEEE 1076 §2.1.1.2).
    pub signal_params: HashSet<Symbol>,
    pub object_origins: HashMap<Symbol, (Symbol, Symbol)>,
    pub ambiguous_types: std::collections::HashSet<Symbol>,
    pub ambiguous_objects: std::collections::HashSet<Symbol>,
    pub subprogs: HashMap<Symbol, Vec<SubprogId>>,
    pub enum_lits: HashMap<Symbol, Vec<TypeId>>,
    pub char_lits: HashMap<char, Vec<TypeId>>,
    pub attrs: HashMap<Symbol, TypeId>,
    /// Architecture/package component declarations: name -> (port, type, mode, has_default).
    pub components: HashMap<Symbol, Vec<(Symbol, TypeId, PortMode, bool)>>,
    /// Component generics: name -> (generic, is_type, has_default).
    pub component_generics: HashMap<Symbol, Vec<(Symbol, bool, bool)>>,
    /// Implicit `GUARD` signals declared by a `block (expr)` in this region.
    pub implicit_guards: std::collections::HashSet<Symbol>,
    /// Nested uninstantiated packages declared in this package (`package inner is ...`).
    pub nested_pkgs: HashMap<Symbol, NestedPkgRef>,
}

/// HIR of a nested package, enough to instantiate it (`package inst is new inner`).
#[derive(Clone, Debug)]
pub struct NestedPkgRef {
    pub file_idx: usize,
    pub pkg: PackageHir,
}

/// Seed clean-room `std.*` and `ieee.*` packages into the type arena & library registry.
pub fn seed_stdlib(
    types: &mut TypeArena,
    subprogs: &mut Vec<SubprogSig>,
    interner: &mut SymbolInterner,
) -> (BuiltinTypes, HashMap<(Symbol, Symbol), PackageScope>) {
    let mut pkgs: HashMap<(Symbol, Symbol), PackageScope> = HashMap::new();

    let error = types.alloc(TypeKind::Error);
    let universal_int = types.alloc(TypeKind::UniversalInt);
    let universal_real = types.alloc(TypeKind::UniversalReal);

    // --- std.standard ---
    let mut std_pkg = PackageScope::default();

    let boolean = alloc_enum(
        types,
        interner,
        &mut std_pkg,
        "boolean",
        &[EnumSpec::Id("false"), EnumSpec::Id("true")],
    );
    let bit = alloc_enum(
        types,
        interner,
        &mut std_pkg,
        "bit",
        &[EnumSpec::Ch('0'), EnumSpec::Ch('1')],
    );
    // IEEE 1076 CHARACTER is Latin-1: NUL..USP, ' '..'~', DEL, C128..C159, then
    // the graphic characters 160 through 255.
    let mut char_lits = Vec::with_capacity(256);
    let ascii_ctrl = [
        "nul", "soh", "stx", "etx", "eot", "enq", "ack", "bel",
        "bs", "ht", "lf", "vt", "ff", "cr", "so", "si",
        "dle", "dc1", "dc2", "dc3", "dc4", "nak", "syn", "etb",
        "can", "em", "sub", "esc", "fsp", "gsp", "rsp", "usp",
    ];
    for &ctrl in &ascii_ctrl {
        char_lits.push(EnumLit::Ident {
            sym: interner.intern_vhdl(ctrl),
            raw: ctrl.to_owned(),
        });
    }
    for c in 32u8..127 {
        char_lits.push(EnumLit::Char(c as char));
    }
    let del_sym = interner.intern_vhdl("del");
    char_lits.push(EnumLit::Ident {
        sym: del_sym,
        raw: "del".to_owned(),
    });
    for i in 128u8..160 {
        let raw = format!("c{i}");
        char_lits.push(EnumLit::Ident {
            sym: interner.intern_vhdl(&raw),
            raw,
        });
    }
    for c in 160u8..=255 {
        char_lits.push(EnumLit::Char(char::from(c)));
    }
    let char_sym = interner.intern_vhdl("character");
    let character = types.alloc(TypeKind::Enum {
        name: char_sym,
        lits: char_lits,
    });
    std_pkg.types.insert(char_sym, character);
    for &ctrl in &ascii_ctrl {
        let s = interner.intern_vhdl(ctrl);
        std_pkg.enum_lits.entry(s).or_default().push(character);
    }
    std_pkg.enum_lits.entry(del_sym).or_default().push(character);
    for i in 128u8..160 {
        let s = interner.intern_vhdl(&format!("c{i}"));
        std_pkg.enum_lits.entry(s).or_default().push(character);
    }
    // Graphic Latin-1 (160-255) lives on the CHARACTER type itself. Do not
    // insert them into char_lits: PackageScope is cloned and merged on every
    // use-clause, and CharLit already always includes builtins.character.
    // char_lit_compatible_with also treats any char as a CHARACTER value.

    let severity_level = alloc_enum(
        types,
        interner,
        &mut std_pkg,
        "severity_level",
        &[
            EnumSpec::Id("note"),
            EnumSpec::Id("warning"),
            EnumSpec::Id("error"),
            EnumSpec::Id("failure"),
        ],
    );

    let int_sym = interner.intern_vhdl("integer");
    let integer = types.alloc(TypeKind::Integer {
        lo: i32::MIN as i64,
        hi: i32::MAX as i64,
    });
    std_pkg.types.insert(int_sym, integer);

    let nat_sym = interner.intern_vhdl("natural");
    let natural = types.alloc(TypeKind::Subtype {
        name: nat_sym,
        base: integer,
        range: Some((0, Dir::To, i32::MAX as i64)),
        index_bounds: Vec::new(),
        elem_subtype: None,
                resolved: false,
    });
    std_pkg.types.insert(nat_sym, natural);

    let pos_sym = interner.intern_vhdl("positive");
    let positive = types.alloc(TypeKind::Subtype {
        name: pos_sym,
        base: integer,
        range: Some((1, Dir::To, i32::MAX as i64)),
        index_bounds: Vec::new(),
        elem_subtype: None,
                resolved: false,
    });
    std_pkg.types.insert(pos_sym, positive);

    let real_sym = interner.intern_vhdl("real");
    let real = types.alloc(TypeKind::Real {
        lo: f64::MIN,
        hi: f64::MAX,
    });
    std_pkg.types.insert(real_sym, real);

    let time_sym = interner.intern_vhdl("time");
    let fs_sym = interner.intern_vhdl("fs");
    let time_units = vec![
        (fs_sym, 1),
        (interner.intern_vhdl("ps"), 1_000),
        (interner.intern_vhdl("ns"), 1_000_000),
        (interner.intern_vhdl("us"), 1_000_000_000),
        (interner.intern_vhdl("ms"), 1_000_000_000_000),
        (interner.intern_vhdl("sec"), 1_000_000_000_000_000),
        (interner.intern_vhdl("min"), 60_000_000_000_000_000),
        (interner.intern_vhdl("hr"), 3_600_000_000_000_000_000),
    ];
    let time = types.alloc(TypeKind::Physical {
        base_unit: fs_sym,
        units: time_units,
    });
    std_pkg.types.insert(time_sym, time);

    let delay_sym = interner.intern_vhdl("delay_length");
    let delay_length = types.alloc(TypeKind::Subtype {
        name: delay_sym,
        base: time,
        range: None,
        index_bounds: Vec::new(),
        elem_subtype: None,
                resolved: false,
    });
    std_pkg.types.insert(delay_sym, delay_length);

    let file_open_kind = alloc_enum(
        types,
        interner,
        &mut std_pkg,
        "file_open_kind",
        &[
            EnumSpec::Id("read_mode"),
            EnumSpec::Id("write_mode"),
            EnumSpec::Id("append_mode"),
        ],
    );
    let file_open_status = alloc_enum(
        types,
        interner,
        &mut std_pkg,
        "file_open_status",
        &[
            EnumSpec::Id("open_ok"),
            EnumSpec::Id("status_error"),
            EnumSpec::Id("name_error"),
            EnumSpec::Id("mode_error"),
        ],
    );

    let string = alloc_unconstrained_array(types, interner, &mut std_pkg, "string", positive, character);
    let bit_vector = alloc_unconstrained_array(types, interner, &mut std_pkg, "bit_vector", natural, bit);
    let boolean_vector = alloc_unconstrained_array(types, interner, &mut std_pkg, "boolean_vector", natural, boolean);
    let integer_vector = alloc_unconstrained_array(types, interner, &mut std_pkg, "integer_vector", natural, integer);
    let real_vector = alloc_unconstrained_array(types, interner, &mut std_pkg, "real_vector", natural, real);
    let time_vector = alloc_unconstrained_array(types, interner, &mut std_pkg, "time_vector", natural, time);

    // Builtin `now`, `rising_edge`, `falling_edge`, `minimum`, `maximum`, `to_string`, standard operators
    add_fn(subprogs, interner, &mut std_pkg, "now", &[], time);
    for ty in [bit, boolean] {
        add_fn(subprogs, interner, &mut std_pkg, "rising_edge", &[ty], boolean);
        add_fn(subprogs, interner, &mut std_pkg, "falling_edge", &[ty], boolean);
    }
    for ty in [integer, real, time, bit, boolean, character] {
        add_fn(subprogs, interner, &mut std_pkg, "minimum", &[ty, ty], ty);
        add_fn(subprogs, interner, &mut std_pkg, "maximum", &[ty, ty], ty);
    }
    for ty in [integer, real, boolean, bit, character, time, bit_vector, severity_level] {
        add_fn(subprogs, interner, &mut std_pkg, "to_string", &[ty], string);
    }
    add_fn_named(
        subprogs,
        interner,
        &mut std_pkg,
        "to_string",
        &[("value", real), ("digits", integer)],
        &[],
        string,
    );
    add_fn_named(
        subprogs,
        interner,
        &mut std_pkg,
        "to_string",
        &[("value", real), ("format", string)],
        &[],
        string,
    );
    add_fn_named(
        subprogs,
        interner,
        &mut std_pkg,
        "to_string",
        &[("value", time), ("unit", time)],
        &[],
        string,
    );
    add_fn(subprogs, interner, &mut std_pkg, "to_hstring", &[bit_vector], string);
    add_fn(subprogs, interner, &mut std_pkg, "to_bstring", &[bit_vector], string);
    add_fn(subprogs, interner, &mut std_pkg, "to_ostring", &[bit_vector], string);
    // IEEE 1076-2008 aliases
    add_fn(subprogs, interner, &mut std_pkg, "to_hex_string", &[bit_vector], string);
    add_fn(subprogs, interner, &mut std_pkg, "to_binary_string", &[bit_vector], string);
    add_fn(subprogs, interner, &mut std_pkg, "to_octal_string", &[bit_vector], string);
    add_fn(subprogs, interner, &mut std_pkg, "\"&\"", &[string, string], string);
    add_fn(subprogs, interner, &mut std_pkg, "\"&\"", &[string, character], string);
    add_fn(subprogs, interner, &mut std_pkg, "\"&\"", &[character, string], string);
    add_fn(subprogs, interner, &mut std_pkg, "\"&\"", &[character, character], string);
    add_fn(subprogs, interner, &mut std_pkg, "\"&\"", &[bit_vector, bit_vector], bit_vector);
    add_fn(subprogs, interner, &mut std_pkg, "\"&\"", &[bit_vector, bit], bit_vector);
    add_fn(subprogs, interner, &mut std_pkg, "\"&\"", &[bit, bit_vector], bit_vector);
    add_fn(subprogs, interner, &mut std_pkg, "\"&\"", &[bit, bit], bit_vector);
    for op in ["\"sll\"", "\"srl\"", "\"sla\"", "\"sra\"", "\"rol\"", "\"ror\""] {
        add_fn(subprogs, interner, &mut std_pkg, op, &[bit_vector, integer], bit_vector);
    }
    for op in ["\"?=\"", "\"?/=\"", "\"?<\"", "\"?<=\"", "\"?>\"", "\"?>=\""] {
        add_fn(subprogs, interner, &mut std_pkg, op, &[bit, bit], bit);
        add_fn(subprogs, interner, &mut std_pkg, op, &[bit_vector, bit_vector], bit);
    }

    // Standard arithmetic/relational/logical operators
    for op in ["\"+\"", "\"-\"", "\"*\"", "\"/\"", "\"mod\"", "\"rem\"", "\"**\""] {
        add_fn(subprogs, interner, &mut std_pkg, op, &[integer, integer], integer);
        add_fn(subprogs, interner, &mut std_pkg, op, &[real, real], real);
    }
    add_fn(subprogs, interner, &mut std_pkg, "\"**\"", &[real, integer], real);
    for op in ["\"+\"", "\"-\""] {
        add_fn(subprogs, interner, &mut std_pkg, op, &[time, time], time);
    }
    add_fn(subprogs, interner, &mut std_pkg, "\"*\"", &[time, integer], time);
    add_fn(subprogs, interner, &mut std_pkg, "\"*\"", &[integer, time], time);
    add_fn(subprogs, interner, &mut std_pkg, "\"*\"", &[time, real], time);
    add_fn(subprogs, interner, &mut std_pkg, "\"*\"", &[real, time], time);
    add_fn(subprogs, interner, &mut std_pkg, "\"/\"", &[time, integer], time);
    add_fn(subprogs, interner, &mut std_pkg, "\"/\"", &[time, real], time);
    add_fn(subprogs, interner, &mut std_pkg, "\"/\"", &[time, time], integer);

    for ty in [boolean, bit, character, integer, real, time, string, bit_vector, severity_level] {
        for op in ["\"=\"", "\"/=\"", "\"<\"", "\"<=\"", "\">\"", "\">=\""] {
            add_fn(subprogs, interner, &mut std_pkg, op, &[ty, ty], boolean);
        }
    }
    for ty in [string, bit_vector, severity_level] {
        add_fn(subprogs, interner, &mut std_pkg, "minimum", &[ty, ty], ty);
        add_fn(subprogs, interner, &mut std_pkg, "maximum", &[ty, ty], ty);
    }
    // IEEE 1076-2008 1-argument array minimum/maximum reductions
    for (arr_ty, elem_ty) in [
        (bit_vector, bit),
        (string, character),
        (integer_vector, integer),
        (boolean_vector, boolean),
        (real_vector, real),
        (time_vector, time),
    ] {
        add_fn(subprogs, interner, &mut std_pkg, "minimum", &[arr_ty], elem_ty);
        add_fn(subprogs, interner, &mut std_pkg, "maximum", &[arr_ty], elem_ty);
    }
    // IEEE 1076 §5.2.4.2 predefined physical time units as `time` constants
    for u in ["fs", "ps", "ns", "us", "ms", "sec", "min", "hr"] {
        let usym = interner.intern_vhdl(u);
        std_pkg.objects.insert(usym, time);
        std_pkg.object_kinds.insert(usym, ObjectKind::Constant);
    }
    for ty in [boolean, bit, bit_vector] {
        for op in ["\"and\"", "\"or\"", "\"nand\"", "\"nor\"", "\"xor\"", "\"xnor\""] {
            add_fn(subprogs, interner, &mut std_pkg, op, &[ty, ty], ty);
        }
        add_fn(subprogs, interner, &mut std_pkg, "\"not\"", &[ty], ty);
    }
    for op in ["\"and\"", "\"or\"", "\"nand\"", "\"nor\"", "\"xor\"", "\"xnor\""] {
        add_fn(subprogs, interner, &mut std_pkg, op, &[bit_vector, bit], bit_vector);
        add_fn(subprogs, interner, &mut std_pkg, op, &[bit, bit_vector], bit_vector);
    }
    add_fn(subprogs, interner, &mut std_pkg, "\"**\"", &[integer, integer], integer);
    add_fn(subprogs, interner, &mut std_pkg, "\"**\"", &[real, integer], real);

    // Forkline native `tbf_abi_v1` HAL intrinsics (shadowed cleanly when user imports `tbf_hal_pkg`)
    add_fn(subprogs, interner, &mut std_pkg, "tbf_abi_version", &[], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_abi_caps", &[], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_abi_wall_ns", &[], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_hal_caps", &[], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_hal_wall_ns", &[], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_hal_has", &[integer], boolean);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_shm_attach", &[string, integer], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_hal_attach", &[string, integer], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_shm_write_u8", &[integer, integer, string], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_shm_read_u8", &[integer, integer, string], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_shm_write_i32", &[integer, integer, integer], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_shm_read_i32", &[integer, integer], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_shm_write_f64", &[integer, integer, real], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_shm_read_f64", &[integer, integer], real);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_hal_write_u8", &[integer, integer, string], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_hal_read_u8", &[integer, integer, string], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_hal_write_i32", &[integer, integer, integer], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_hal_read_i32", &[integer, integer], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_hal_write_f64", &[integer, integer, real], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_hal_read_f64", &[integer, integer], real);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_hal_load_u8", &[integer, string], integer);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_hal_save_u8", &[integer, string], integer);
    add_proc_with_opt(subprogs, interner, &mut std_pkg, "tbf_checkpoint", &[string], &[integer]);
    add_proc_with_opt(subprogs, interner, &mut std_pkg, "tbf_hal_checkpoint", &[string], &[integer]);
    add_proc_with_opt(subprogs, interner, &mut std_pkg, "tbf_ckpt_enter", &[string], &[integer]);
    add_proc_with_opt(subprogs, interner, &mut std_pkg, "tbf_xguard_set", &[string, integer], &[]);
    add_proc_with_opt(subprogs, interner, &mut std_pkg, "tbf_fault_load", &[string], &[integer]);
    add_proc_with_opt(subprogs, interner, &mut std_pkg, "tbf_fault_load_c", &[string], &[integer]);
    add_proc_with_opt(subprogs, interner, &mut std_pkg, "tbf_cov_reset", &[], &[]);
    add_fn(subprogs, interner, &mut std_pkg, "tbf_cov_delta", &[], integer);
    add_proc_with_opt(subprogs, interner, &mut std_pkg, "tbf_cone_dump", &[string], &[string]);
    add_proc_with_opt(subprogs, interner, &mut std_pkg, "tbf_hal_free", &[integer], &[]);
    add_proc_with_opt(subprogs, interner, &mut std_pkg, "tbf_hal_clear", &[], &[]);
    add_proc_with_opt(subprogs, interner, &mut std_pkg, "tbf_net_write_frame", &[string], &[integer]);
    add_proc_with_opt(subprogs, interner, &mut std_pkg, "tbf_net_flush_pcap", &[string], &[integer]);

    let std_lib = interner.intern_vhdl("std");
    let standard_name = interner.intern_vhdl("standard");
    pkgs.insert((std_lib, standard_name), std_pkg);

    // --- std.textio ---
    let mut textio_pkg = PackageScope::default();
    let line_sym = interner.intern_vhdl("line");
    let line = types.alloc(TypeKind::Access { target: string });
    textio_pkg.types.insert(line_sym, line);
    let text_sym = interner.intern_vhdl("text");
    let text = types.alloc(TypeKind::File { elem: string });
    textio_pkg.types.insert(text_sym, text);
    let side = alloc_enum(
        types,
        interner,
        &mut textio_pkg,
        "side",
        &[EnumSpec::Id("right"), EnumSpec::Id("left")],
    );
    textio_pkg.types.insert(interner.intern_vhdl("width"), natural);
    let input_sym = interner.intern_vhdl("input");
    let output_sym = interner.intern_vhdl("output");
    textio_pkg.objects.insert(input_sym, text);
    textio_pkg.object_kinds.insert(input_sym, ObjectKind::File);
    textio_pkg.objects.insert(output_sym, text);
    textio_pkg.object_kinds.insert(output_sym, ObjectKind::File);
    add_proc_named(
        subprogs,
        interner,
        &mut textio_pkg,
        "file_open",
        &[("f", text), ("external_name", string)],
        &[("open_kind", file_open_kind)],
    );
    add_proc_named(
        subprogs,
        interner,
        &mut textio_pkg,
        "file_open",
        &[
            ("status", file_open_status),
            ("f", text),
            ("external_name", string),
        ],
        &[("open_kind", file_open_kind)],
    );
    add_proc(subprogs, interner, &mut textio_pkg, "file_close", &[text]);
    add_proc(subprogs, interner, &mut textio_pkg, "flush", &[text]);
    add_fn(subprogs, interner, &mut textio_pkg, "endfile", &[text], boolean);
    add_proc(subprogs, interner, &mut textio_pkg, "readline", &[text, line]);
    add_proc(subprogs, interner, &mut textio_pkg, "writeline", &[text, line]);
    add_proc_named(
        subprogs,
        interner,
        &mut textio_pkg,
        "write",
        &[("f", text), ("value", string)],
        &[("justified", side), ("field", natural)],
    );
    add_proc(subprogs, interner, &mut textio_pkg, "deallocate", &[line]);
    add_proc_with_opt(subprogs, interner, &mut textio_pkg, "tee", &[text, line], &[]);
    add_proc(subprogs, interner, &mut textio_pkg, "sread", &[line, string, natural]);
    add_proc(subprogs, interner, &mut textio_pkg, "string_read", &[line, string, natural]);
    for ty in [string, integer, boolean, bit, bit_vector, character] {
        add_proc_named(
            subprogs,
            interner,
            &mut textio_pkg,
            "write",
            &[("l", line), ("value", ty)],
            &[("justified", side), ("field", natural)],
        );
        add_proc_named(
            subprogs,
            interner,
            &mut textio_pkg,
            "read",
            &[("l", line), ("value", ty)],
            &[("good", boolean)],
        );
    }
    add_proc_named(
        subprogs,
        interner,
        &mut textio_pkg,
        "write",
        &[("l", line), ("value", time)],
        &[("justified", side), ("field", natural), ("unit", time)],
    );
    add_proc_named(
        subprogs,
        interner,
        &mut textio_pkg,
        "read",
        &[("l", line), ("value", time)],
        &[("good", boolean)],
    );
    add_proc_named(
        subprogs,
        interner,
        &mut textio_pkg,
        "write",
        &[("l", line), ("value", real)],
        &[("justified", side), ("field", natural), ("digits", natural)],
    );
    add_proc_named(
        subprogs,
        interner,
        &mut textio_pkg,
        "write",
        &[("l", line), ("value", real), ("format", string)],
        &[],
    );
    add_proc_named(
        subprogs,
        interner,
        &mut textio_pkg,
        "read",
        &[("l", line), ("value", real)],
        &[("good", boolean)],
    );
    add_fn_named(
        subprogs,
        interner,
        &mut textio_pkg,
        "justify",
        &[("value", string)],
        &[("justified", side), ("field", natural)],
        string,
    );
    for proc_name in ["hwrite", "owrite", "bwrite", "swrite"] {
        add_proc_with_opt(subprogs, interner, &mut textio_pkg, proc_name, &[line, bit_vector], &[side, natural]);
        add_proc_with_opt(subprogs, interner, &mut textio_pkg, proc_name, &[line, string], &[side, natural]);
    }
    for proc_name in ["hread", "oread", "bread", "sread"] {
        add_proc_with_opt(subprogs, interner, &mut textio_pkg, proc_name, &[line, bit_vector], &[boolean]);
        add_proc_with_opt(subprogs, interner, &mut textio_pkg, proc_name, &[line, string], &[natural]);
    }
    let textio_name = interner.intern_vhdl("textio");
    pkgs.insert((std_lib, textio_name), textio_pkg);

    // --- std.env ---
    let mut env_pkg = PackageScope::default();
    add_proc_with_opt(subprogs, interner, &mut env_pkg, "stop", &[], &[integer]);
    add_proc_with_opt(subprogs, interner, &mut env_pkg, "finish", &[], &[integer]);
    add_fn(subprogs, interner, &mut env_pkg, "resolution_limit", &[], delay_length);
    add_fn(subprogs, interner, &mut env_pkg, "getenv", &[string], string);
    let env_name = interner.intern_vhdl("env");
    pkgs.insert((std_lib, env_name), env_pkg);

    // --- ieee.std_logic_1164 ---
    let ieee_lib = interner.intern_vhdl("ieee");
    let mut sl1164 = PackageScope::default();
    let std_ulogic = alloc_enum(
        types,
        interner,
        &mut sl1164,
        "std_ulogic",
        &[
            EnumSpec::Ch('U'),
            EnumSpec::Ch('X'),
            EnumSpec::Ch('0'),
            EnumSpec::Ch('1'),
            EnumSpec::Ch('Z'),
            EnumSpec::Ch('W'),
            EnumSpec::Ch('L'),
            EnumSpec::Ch('H'),
            EnumSpec::Ch('-'),
        ],
    );
    let sl_sym = interner.intern_vhdl("std_logic");
    let std_logic = types.alloc(TypeKind::Subtype {
        name: sl_sym,
        base: std_ulogic,
        range: None,
        index_bounds: Vec::new(),
        elem_subtype: None,
                resolved: true,
    });
    sl1164.types.insert(sl_sym, std_logic);
    for sub in ["x01", "x01z", "ux01", "ux01z"] {
        let s = interner.intern_vhdl(sub);
        let t = types.alloc(TypeKind::Subtype {
            name: s,
            base: std_ulogic,
            range: None,
            index_bounds: Vec::new(),
            elem_subtype: None,
                        resolved: true,
        });
        sl1164.types.insert(s, t);
    }

    let std_ulogic_vector =
        alloc_unconstrained_array(types, interner, &mut sl1164, "std_ulogic_vector", natural, std_ulogic);
    let slv_sym = interner.intern_vhdl("std_logic_vector");
    let std_logic_vector = types.alloc(TypeKind::Subtype {
        name: slv_sym,
        base: std_ulogic_vector,
        range: None,
        index_bounds: Vec::new(),
        elem_subtype: None,
                resolved: true,
    });
    sl1164.types.insert(slv_sym, std_logic_vector);

    // Functions & operators in std_logic_1164
    add_fn(subprogs, interner, &mut sl1164, "rising_edge", &[std_ulogic], boolean);
    add_fn(subprogs, interner, &mut sl1164, "falling_edge", &[std_ulogic], boolean);
    add_fn(subprogs, interner, &mut sl1164, "is_x", &[std_ulogic], boolean);
    add_fn(subprogs, interner, &mut sl1164, "is_x", &[std_ulogic_vector], boolean);
    add_fn(subprogs, interner, &mut sl1164, "is_x", &[std_logic_vector], boolean);
    add_fn(subprogs, interner, &mut sl1164, "to_bit", &[std_ulogic], bit);
    add_fn(subprogs, interner, &mut sl1164, "to_stdulogic", &[bit], std_ulogic);
    add_fn(subprogs, interner, &mut sl1164, "to_stdlogicvector", &[bit_vector], std_logic_vector);
    add_fn(subprogs, interner, &mut sl1164, "to_stdlogicvector", &[std_ulogic_vector], std_logic_vector);
    add_fn(subprogs, interner, &mut sl1164, "to_stdulogicvector", &[bit_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut sl1164, "to_stdulogicvector", &[std_logic_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut sl1164, "to_slv", &[bit_vector], std_logic_vector);
    add_fn(subprogs, interner, &mut sl1164, "to_slv", &[std_ulogic_vector], std_logic_vector);
    add_fn(subprogs, interner, &mut sl1164, "to_sulv", &[bit_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut sl1164, "to_sulv", &[std_logic_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut sl1164, "to_bitvector", &[std_ulogic_vector], bit_vector);
    for f in ["to_x01", "to_x01z", "to_ux01", "to_ux01z", "to_01"] {
        add_fn(subprogs, interner, &mut sl1164, f, &[std_ulogic], std_ulogic);
        add_fn(subprogs, interner, &mut sl1164, f, &[std_ulogic_vector], std_ulogic_vector);
    }
    add_fn(subprogs, interner, &mut sl1164, "to_01", &[std_ulogic, std_ulogic], std_ulogic);
    add_fn(subprogs, interner, &mut sl1164, "to_01", &[std_ulogic_vector, std_ulogic], std_ulogic_vector);
    add_fn(subprogs, interner, &mut sl1164, "to_string", &[std_ulogic], string);
    add_fn(subprogs, interner, &mut sl1164, "to_string", &[std_ulogic_vector], string);
    add_fn(subprogs, interner, &mut sl1164, "to_hstring", &[std_ulogic_vector], string);
    add_fn(subprogs, interner, &mut sl1164, "to_bstring", &[std_ulogic_vector], string);
    add_fn(subprogs, interner, &mut sl1164, "to_ostring", &[std_ulogic_vector], string);
    add_fn(subprogs, interner, &mut sl1164, "to_bv", &[std_ulogic_vector], bit_vector);
    add_fn(subprogs, interner, &mut sl1164, "to_bv", &[std_ulogic_vector, bit], bit_vector);
    for alias_name in ["to_slv", "to_sulv"] {
        add_fn(subprogs, interner, &mut sl1164, alias_name, &[bit_vector], std_logic_vector);
        add_fn(subprogs, interner, &mut sl1164, alias_name, &[std_ulogic_vector], std_logic_vector);
    }
    add_fn(subprogs, interner, &mut sl1164, "minimum", &[std_ulogic, std_ulogic], std_ulogic);
    add_fn(subprogs, interner, &mut sl1164, "maximum", &[std_ulogic, std_ulogic], std_ulogic);
    add_fn(subprogs, interner, &mut sl1164, "minimum", &[std_ulogic_vector, std_ulogic_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut sl1164, "maximum", &[std_ulogic_vector, std_ulogic_vector], std_ulogic_vector);
    for op in ["\"and\"", "\"or\"", "\"nand\"", "\"nor\"", "\"xor\"", "\"xnor\""] {
        add_fn(subprogs, interner, &mut sl1164, op, &[std_ulogic, std_ulogic], std_ulogic);
        add_fn(subprogs, interner, &mut sl1164, op, &[std_ulogic_vector, std_ulogic_vector], std_ulogic_vector);
        add_fn(subprogs, interner, &mut sl1164, op, &[std_ulogic_vector, std_ulogic], std_ulogic_vector);
        add_fn(subprogs, interner, &mut sl1164, op, &[std_ulogic, std_ulogic_vector], std_ulogic_vector);
    }
    add_fn(subprogs, interner, &mut sl1164, "\"not\"", &[std_ulogic], std_ulogic);
    add_fn(subprogs, interner, &mut sl1164, "\"not\"", &[std_ulogic_vector], std_ulogic_vector);
    for op in ["\"sll\"", "\"srl\"", "\"rol\"", "\"ror\""] {
        add_fn(subprogs, interner, &mut sl1164, op, &[std_ulogic_vector, integer], std_ulogic_vector);
    }
    for op in ["\"=\"", "\"/=\"", "\"<\"", "\"<=\"", "\">\"", "\">=\""] {
        add_fn(subprogs, interner, &mut sl1164, op, &[std_ulogic, std_ulogic], boolean);
        add_fn(subprogs, interner, &mut sl1164, op, &[std_ulogic_vector, std_ulogic_vector], boolean);
    }
    for op in ["\"?=\"", "\"?/=\"", "\"?<\"", "\"?<=\"", "\"?>\"", "\"?>=\""] {
        add_fn(subprogs, interner, &mut sl1164, op, &[std_ulogic, std_ulogic], std_ulogic);
        add_fn(subprogs, interner, &mut sl1164, op, &[std_ulogic_vector, std_ulogic_vector], std_ulogic);
    }
    add_fn(subprogs, interner, &mut sl1164, "\"&\"", &[std_ulogic_vector, std_ulogic_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut sl1164, "\"&\"", &[std_ulogic_vector, std_ulogic], std_ulogic_vector);
    add_fn(subprogs, interner, &mut sl1164, "\"&\"", &[std_ulogic, std_ulogic_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut sl1164, "\"&\"", &[std_ulogic, std_ulogic], std_ulogic_vector);
    // VHDL-2008 textio extensions in std_logic_1164
    for ty in [std_ulogic, std_ulogic_vector] {
        add_proc_with_opt(subprogs, interner, &mut sl1164, "write", &[line, ty], &[side, natural]);
        add_proc_with_opt(subprogs, interner, &mut sl1164, "read", &[line, ty], &[boolean]);
    }
    for proc_name in ["hwrite", "owrite", "bwrite"] {
        add_proc_with_opt(subprogs, interner, &mut sl1164, proc_name, &[line, std_ulogic_vector], &[side, natural]);
    }
    for proc_name in ["hread", "oread", "bread"] {
        add_proc_with_opt(subprogs, interner, &mut sl1164, proc_name, &[line, std_ulogic_vector], &[boolean]);
    }

    let sl1164_name = interner.intern_vhdl("std_logic_1164");
    pkgs.insert((ieee_lib, sl1164_name), sl1164);

    // --- ieee.std_logic_textio ---
    let mut sl_textio = PackageScope::default();
    for ty in [std_ulogic, std_ulogic_vector] {
        add_proc_with_opt(subprogs, interner, &mut sl_textio, "write", &[line, ty], &[side, natural]);
        add_proc_with_opt(subprogs, interner, &mut sl_textio, "read", &[line, ty], &[boolean]);
    }
    for proc_name in ["hwrite", "owrite", "bwrite"] {
        add_proc_with_opt(subprogs, interner, &mut sl_textio, proc_name, &[line, std_ulogic_vector], &[side, natural]);
    }
    for proc_name in ["hread", "oread", "bread"] {
        add_proc_with_opt(subprogs, interner, &mut sl_textio, proc_name, &[line, std_ulogic_vector], &[boolean]);
    }
    let sl_textio_name = interner.intern_vhdl("std_logic_textio");
    pkgs.insert((ieee_lib, sl_textio_name), sl_textio);

    // --- ieee.numeric_std ---
    let mut num_std = PackageScope::default();
    let u_uns = alloc_unconstrained_array(types, interner, &mut num_std, "unresolved_unsigned", natural, std_ulogic);
    let u_sgn = alloc_unconstrained_array(types, interner, &mut num_std, "unresolved_signed", natural, std_ulogic);
    num_std.types.insert(interner.intern_vhdl("u_unsigned"), u_uns);
    num_std.types.insert(interner.intern_vhdl("u_signed"), u_sgn);
    let uns_sym = interner.intern_vhdl("unsigned");
    let unsigned = types.alloc(TypeKind::Subtype {
        name: uns_sym,
        base: u_uns,
        range: None,
        index_bounds: Vec::new(),
        elem_subtype: None,
                resolved: true,
    });
    num_std.types.insert(uns_sym, unsigned);
    let sgn_sym = interner.intern_vhdl("signed");
    let signed = types.alloc(TypeKind::Subtype {
        name: sgn_sym,
        base: u_sgn,
        range: None,
        index_bounds: Vec::new(),
        elem_subtype: None,
                resolved: true,
    });
    num_std.types.insert(sgn_sym, signed);

    add_fn(subprogs, interner, &mut num_std, "to_integer", &[unsigned], natural);
    add_fn(subprogs, interner, &mut num_std, "to_integer", &[signed], integer);
    add_fn(subprogs, interner, &mut num_std, "to_unsigned", &[natural, natural], unsigned);
    add_fn(subprogs, interner, &mut num_std, "to_unsigned", &[natural, unsigned], unsigned);
    add_fn(subprogs, interner, &mut num_std, "to_signed", &[integer, natural], signed);
    add_fn(subprogs, interner, &mut num_std, "to_signed", &[integer, signed], signed);
    add_fn(subprogs, interner, &mut num_std, "resize", &[unsigned, natural], unsigned);
    add_fn(subprogs, interner, &mut num_std, "resize", &[signed, natural], signed);
    add_fn(subprogs, interner, &mut num_std, "resize", &[unsigned, unsigned], unsigned);
    add_fn(subprogs, interner, &mut num_std, "resize", &[signed, signed], signed);
    add_fn(subprogs, interner, &mut num_std, "shift_left", &[unsigned, natural], unsigned);
    add_fn(subprogs, interner, &mut num_std, "shift_right", &[unsigned, natural], unsigned);
    add_fn(subprogs, interner, &mut num_std, "shift_left", &[signed, natural], signed);
    add_fn(subprogs, interner, &mut num_std, "shift_right", &[signed, natural], signed);
    add_fn(subprogs, interner, &mut num_std, "rotate_left", &[unsigned, natural], unsigned);
    add_fn(subprogs, interner, &mut num_std, "rotate_right", &[unsigned, natural], unsigned);
    add_fn(subprogs, interner, &mut num_std, "rotate_left", &[signed, natural], signed);
    add_fn(subprogs, interner, &mut num_std, "rotate_right", &[signed, natural], signed);
    add_fn(subprogs, interner, &mut num_std, "std_match", &[std_ulogic, std_ulogic], boolean);
    add_fn(subprogs, interner, &mut num_std, "std_match", &[std_ulogic_vector, std_ulogic_vector], boolean);
    add_fn(subprogs, interner, &mut num_std, "std_match", &[unsigned, unsigned], boolean);
    add_fn(subprogs, interner, &mut num_std, "std_match", &[signed, signed], boolean);
    add_fn(subprogs, interner, &mut num_std, "to_01", &[unsigned], unsigned);
    add_fn(subprogs, interner, &mut num_std, "to_01", &[signed], signed);
    add_fn(subprogs, interner, &mut num_std, "to_01", &[unsigned, std_ulogic], unsigned);
    add_fn(subprogs, interner, &mut num_std, "to_01", &[signed, std_ulogic], signed);
    add_fn(subprogs, interner, &mut num_std, "to_string", &[unsigned], string);
    add_fn(subprogs, interner, &mut num_std, "to_string", &[signed], string);
    add_fn(subprogs, interner, &mut num_std, "to_hstring", &[unsigned], string);
    add_fn(subprogs, interner, &mut num_std, "to_hstring", &[signed], string);
    add_fn(subprogs, interner, &mut num_std, "to_bstring", &[unsigned], string);
    add_fn(subprogs, interner, &mut num_std, "to_bstring", &[signed], string);
    add_fn(subprogs, interner, &mut num_std, "to_ostring", &[unsigned], string);
    add_fn(subprogs, interner, &mut num_std, "to_ostring", &[signed], string);
    add_fn(subprogs, interner, &mut num_std, "minimum", &[unsigned, unsigned], unsigned);
    add_fn(subprogs, interner, &mut num_std, "maximum", &[unsigned, unsigned], unsigned);
    add_fn(subprogs, interner, &mut num_std, "minimum", &[signed, signed], signed);
    add_fn(subprogs, interner, &mut num_std, "maximum", &[signed, signed], signed);
    for ty in [unsigned, signed] {
        add_fn(subprogs, interner, &mut num_std, "to_x01", &[ty], ty);
        add_fn(subprogs, interner, &mut num_std, "to_x01z", &[ty], ty);
        add_fn(subprogs, interner, &mut num_std, "to_ux01", &[ty], ty);
        add_fn(subprogs, interner, &mut num_std, "find_leftmost", &[ty, std_ulogic], integer);
        add_fn(subprogs, interner, &mut num_std, "find_rightmost", &[ty, std_ulogic], integer);
        add_proc_named(
            subprogs,
            interner,
            &mut num_std,
            "write",
            &[("l", line), ("value", ty)],
            &[("justified", side), ("field", natural)],
        );
        add_proc_named(
            subprogs,
            interner,
            &mut num_std,
            "read",
            &[("l", line), ("value", ty)],
            &[("good", boolean)],
        );
        for proc_name in ["hwrite", "owrite", "bwrite"] {
            add_proc_with_opt(subprogs, interner, &mut num_std, proc_name, &[line, ty], &[side, natural]);
        }
        for proc_name in ["hread", "oread", "bread"] {
            add_proc_with_opt(subprogs, interner, &mut num_std, proc_name, &[line, ty], &[boolean]);
        }
    }

    // Overloaded arithmetic, relational, logic, shift, and concat operators for unsigned & signed
    for (vec_ty, scalar_ty) in [(unsigned, natural), (signed, integer)] {
        for op in ["\"+\"", "\"-\"", "\"*\"", "\"/\"", "\"mod\"", "\"rem\""] {
            add_fn(subprogs, interner, &mut num_std, op, &[vec_ty, vec_ty], vec_ty);
            add_fn(subprogs, interner, &mut num_std, op, &[vec_ty, scalar_ty], vec_ty);
            add_fn(subprogs, interner, &mut num_std, op, &[scalar_ty, vec_ty], vec_ty);
        }
        for op in ["\"+\"", "\"-\""] {
            add_fn(subprogs, interner, &mut num_std, op, &[vec_ty, std_ulogic], vec_ty);
            add_fn(subprogs, interner, &mut num_std, op, &[std_ulogic, vec_ty], vec_ty);
        }
        for op in ["\"sll\"", "\"srl\"", "\"sla\"", "\"sra\"", "\"rol\"", "\"ror\""] {
            add_fn(subprogs, interner, &mut num_std, op, &[vec_ty, integer], vec_ty);
        }
        for op in ["\"=\"", "\"/=\"", "\"<\"", "\"<=\"", "\">\"", "\">=\""] {
            add_fn(subprogs, interner, &mut num_std, op, &[vec_ty, vec_ty], boolean);
            add_fn(subprogs, interner, &mut num_std, op, &[vec_ty, scalar_ty], boolean);
            add_fn(subprogs, interner, &mut num_std, op, &[scalar_ty, vec_ty], boolean);
        }
        for op in ["\"?=\"", "\"?/=\"", "\"?<\"", "\"?<=\"", "\"?>\"", "\"?>=\""] {
            add_fn(subprogs, interner, &mut num_std, op, &[vec_ty, vec_ty], std_ulogic);
            add_fn(subprogs, interner, &mut num_std, op, &[vec_ty, scalar_ty], std_ulogic);
            add_fn(subprogs, interner, &mut num_std, op, &[scalar_ty, vec_ty], std_ulogic);
        }
        for op in ["\"and\"", "\"or\"", "\"nand\"", "\"nor\"", "\"xor\"", "\"xnor\""] {
            add_fn(subprogs, interner, &mut num_std, op, &[vec_ty, vec_ty], vec_ty);
            add_fn(subprogs, interner, &mut num_std, op, &[vec_ty, std_ulogic], vec_ty);
            add_fn(subprogs, interner, &mut num_std, op, &[std_ulogic, vec_ty], vec_ty);
        }
        add_fn(subprogs, interner, &mut num_std, "\"not\"", &[vec_ty], vec_ty);
        add_fn(subprogs, interner, &mut num_std, "\"&\"", &[vec_ty, vec_ty], vec_ty);
        add_fn(subprogs, interner, &mut num_std, "\"&\"", &[vec_ty, std_ulogic], vec_ty);
        add_fn(subprogs, interner, &mut num_std, "\"&\"", &[std_ulogic, vec_ty], vec_ty);
    }
    add_fn(subprogs, interner, &mut num_std, "\"-\"", &[signed], signed);
    add_fn(subprogs, interner, &mut num_std, "\"abs\"", &[signed], signed);
    add_fn(subprogs, interner, &mut num_std, "is_x", &[unsigned], boolean);
    add_fn(subprogs, interner, &mut num_std, "is_x", &[signed], boolean);

    let num_std_name = interner.intern_vhdl("numeric_std");
    pkgs.insert((ieee_lib, num_std_name), num_std);

    // --- ieee.numeric_bit (IEEE 1076.3 bit-based unsigned/signed) ---
    let mut num_bit = PackageScope::default();
    let nb_uns = alloc_unconstrained_array(types, interner, &mut num_bit, "unsigned", natural, bit);
    let nb_sgn = alloc_unconstrained_array(types, interner, &mut num_bit, "signed", natural, bit);
    add_fn(subprogs, interner, &mut num_bit, "to_integer", &[nb_uns], natural);
    add_fn(subprogs, interner, &mut num_bit, "to_integer", &[nb_sgn], integer);
    add_fn(subprogs, interner, &mut num_bit, "to_unsigned", &[natural, natural], nb_uns);
    add_fn(subprogs, interner, &mut num_bit, "to_unsigned", &[natural, nb_uns], nb_uns);
    add_fn(subprogs, interner, &mut num_bit, "to_signed", &[integer, natural], nb_sgn);
    add_fn(subprogs, interner, &mut num_bit, "to_signed", &[integer, nb_sgn], nb_sgn);
    for ty in [nb_uns, nb_sgn] {
        add_fn(subprogs, interner, &mut num_bit, "resize", &[ty, natural], ty);
        add_fn(subprogs, interner, &mut num_bit, "resize", &[ty, ty], ty);
        add_fn(subprogs, interner, &mut num_bit, "shift_left", &[ty, natural], ty);
        add_fn(subprogs, interner, &mut num_bit, "shift_right", &[ty, natural], ty);
        add_fn(subprogs, interner, &mut num_bit, "rotate_left", &[ty, natural], ty);
        add_fn(subprogs, interner, &mut num_bit, "rotate_right", &[ty, natural], ty);
        add_fn(subprogs, interner, &mut num_bit, "find_leftmost", &[ty, bit], integer);
        add_fn(subprogs, interner, &mut num_bit, "find_rightmost", &[ty, bit], integer);
        add_fn(subprogs, interner, &mut num_bit, "minimum", &[ty, ty], ty);
        add_fn(subprogs, interner, &mut num_bit, "maximum", &[ty, ty], ty);
        add_fn(subprogs, interner, &mut num_bit, "minimum", &[ty, integer], ty);
        add_fn(subprogs, interner, &mut num_bit, "minimum", &[integer, ty], ty);
        add_fn(subprogs, interner, &mut num_bit, "maximum", &[ty, integer], ty);
        add_fn(subprogs, interner, &mut num_bit, "maximum", &[integer, ty], ty);
        add_fn(subprogs, interner, &mut num_bit, "minimum", &[ty], bit);
        add_fn(subprogs, interner, &mut num_bit, "maximum", &[ty], bit);
        add_fn(subprogs, interner, &mut num_bit, "to_string", &[ty], string);
        add_fn(subprogs, interner, &mut num_bit, "to_bstring", &[ty], string);
        add_fn(subprogs, interner, &mut num_bit, "to_hstring", &[ty], string);
        add_fn(subprogs, interner, &mut num_bit, "to_ostring", &[ty], string);
        add_proc_named(
            subprogs,
            interner,
            &mut num_bit,
            "write",
            &[("l", line), ("value", ty)],
            &[("justified", side), ("field", natural)],
        );
        add_proc_named(
            subprogs,
            interner,
            &mut num_bit,
            "read",
            &[("l", line), ("value", ty)],
            &[("good", boolean)],
        );
        for proc_name in ["hwrite", "owrite", "bwrite"] {
            add_proc_with_opt(subprogs, interner, &mut num_bit, proc_name, &[line, ty], &[side, natural]);
        }
        for proc_name in ["hread", "oread", "bread"] {
            add_proc_with_opt(subprogs, interner, &mut num_bit, proc_name, &[line, ty], &[boolean]);
        }
        for op in ["\"+\"", "\"-\"", "\"*\"", "\"/\"", "\"mod\"", "\"rem\""] {
            add_fn(subprogs, interner, &mut num_bit, op, &[ty, ty], ty);
            add_fn(subprogs, interner, &mut num_bit, op, &[ty, integer], ty);
            add_fn(subprogs, interner, &mut num_bit, op, &[integer, ty], ty);
            add_fn(subprogs, interner, &mut num_bit, op, &[ty, bit], ty);
            add_fn(subprogs, interner, &mut num_bit, op, &[bit, ty], ty);
        }
        for op in ["\"=\"", "\"/=\"", "\"<\"", "\"<=\"", "\">\"", "\">=\""] {
            add_fn(subprogs, interner, &mut num_bit, op, &[ty, ty], boolean);
            add_fn(subprogs, interner, &mut num_bit, op, &[ty, integer], boolean);
            add_fn(subprogs, interner, &mut num_bit, op, &[integer, ty], boolean);
        }
        for op in ["\"?=\"", "\"?/=\"", "\"?<\"", "\"?<=\"", "\"?>\"", "\"?>=\""] {
            add_fn(subprogs, interner, &mut num_bit, op, &[ty, ty], bit);
            add_fn(subprogs, interner, &mut num_bit, op, &[ty, integer], bit);
            add_fn(subprogs, interner, &mut num_bit, op, &[integer, ty], bit);
        }
        for op in ["\"and\"", "\"or\"", "\"nand\"", "\"nor\"", "\"xor\"", "\"xnor\""] {
            add_fn(subprogs, interner, &mut num_bit, op, &[ty, ty], ty);
            add_fn(subprogs, interner, &mut num_bit, op, &[ty, bit], ty);
            add_fn(subprogs, interner, &mut num_bit, op, &[bit, ty], ty);
        }
        add_fn(subprogs, interner, &mut num_bit, "\"not\"", &[ty], ty);
        for op in ["\"sll\"", "\"srl\"", "\"sla\"", "\"sra\"", "\"rol\"", "\"ror\""] {
            add_fn(subprogs, interner, &mut num_bit, op, &[ty, integer], ty);
        }
        add_fn(subprogs, interner, &mut num_bit, "\"&\"", &[ty, ty], ty);
        add_fn(subprogs, interner, &mut num_bit, "\"&\"", &[ty, bit], ty);
        add_fn(subprogs, interner, &mut num_bit, "\"&\"", &[bit, ty], ty);
    }
    add_fn(subprogs, interner, &mut num_bit, "\"abs\"", &[nb_sgn], nb_sgn);
    add_fn(subprogs, interner, &mut num_bit, "\"-\"", &[nb_sgn], nb_sgn);
    let num_bit_name = interner.intern_vhdl("numeric_bit");
    pkgs.insert((ieee_lib, num_bit_name), num_bit);

    // --- ieee.numeric_bit_unsigned (VHDL-2008 unsigned arithmetic on bit_vector) ---
    let mut num_bit_uns = PackageScope::default();
    add_fn(subprogs, interner, &mut num_bit_uns, "to_integer", &[bit_vector], natural);
    for fnm in ["to_bitvector", "to_bv", "to_bit_vector"] {
        add_fn(subprogs, interner, &mut num_bit_uns, fnm, &[natural, natural], bit_vector);
        add_fn(subprogs, interner, &mut num_bit_uns, fnm, &[natural, bit_vector], bit_vector);
    }
    add_fn(subprogs, interner, &mut num_bit_uns, "resize", &[bit_vector, natural], bit_vector);
    add_fn(subprogs, interner, &mut num_bit_uns, "resize", &[bit_vector, bit_vector], bit_vector);
    add_fn(subprogs, interner, &mut num_bit_uns, "shift_left", &[bit_vector, natural], bit_vector);
    add_fn(subprogs, interner, &mut num_bit_uns, "shift_right", &[bit_vector, natural], bit_vector);
    add_fn(subprogs, interner, &mut num_bit_uns, "rotate_left", &[bit_vector, natural], bit_vector);
    add_fn(subprogs, interner, &mut num_bit_uns, "rotate_right", &[bit_vector, natural], bit_vector);
    add_fn(subprogs, interner, &mut num_bit_uns, "find_leftmost", &[bit_vector, bit], integer);
    add_fn(subprogs, interner, &mut num_bit_uns, "find_rightmost", &[bit_vector, bit], integer);
    add_fn(subprogs, interner, &mut num_bit_uns, "minimum", &[bit_vector, bit_vector], bit_vector);
    add_fn(subprogs, interner, &mut num_bit_uns, "maximum", &[bit_vector, bit_vector], bit_vector);
    add_fn(subprogs, interner, &mut num_bit_uns, "minimum", &[bit_vector, natural], bit_vector);
    add_fn(subprogs, interner, &mut num_bit_uns, "minimum", &[natural, bit_vector], bit_vector);
    add_fn(subprogs, interner, &mut num_bit_uns, "maximum", &[bit_vector, natural], bit_vector);
    add_fn(subprogs, interner, &mut num_bit_uns, "maximum", &[natural, bit_vector], bit_vector);
    for op in ["\"+\"", "\"-\"", "\"*\"", "\"/\"", "\"mod\"", "\"rem\""] {
        add_fn(subprogs, interner, &mut num_bit_uns, op, &[bit_vector, bit_vector], bit_vector);
        add_fn(subprogs, interner, &mut num_bit_uns, op, &[bit_vector, natural], bit_vector);
        add_fn(subprogs, interner, &mut num_bit_uns, op, &[natural, bit_vector], bit_vector);
    }
    for op in ["\"+\"", "\"-\""] {
        add_fn(subprogs, interner, &mut num_bit_uns, op, &[bit_vector, bit], bit_vector);
        add_fn(subprogs, interner, &mut num_bit_uns, op, &[bit, bit_vector], bit_vector);
    }
    for op in ["\"=\"", "\"/=\"", "\"<\"", "\"<=\"", "\">\"", "\">=\""] {
        add_fn(subprogs, interner, &mut num_bit_uns, op, &[bit_vector, natural], boolean);
        add_fn(subprogs, interner, &mut num_bit_uns, op, &[natural, bit_vector], boolean);
    }
    for op in ["\"?=\"", "\"?/=\"", "\"?<\"", "\"?<=\"", "\"?>\"", "\"?>=\""] {
        add_fn(subprogs, interner, &mut num_bit_uns, op, &[bit_vector, natural], bit);
        add_fn(subprogs, interner, &mut num_bit_uns, op, &[natural, bit_vector], bit);
    }
    let num_bit_uns_name = interner.intern_vhdl("numeric_bit_unsigned");
    pkgs.insert((ieee_lib, num_bit_uns_name), num_bit_uns);

    // --- ieee.std_logic_misc (Synopsys reduction functions widely used in industrial RTL) ---
    let mut sl_misc = PackageScope::default();
    for f in [
        "and_reduce",
        "nand_reduce",
        "or_reduce",
        "nor_reduce",
        "xor_reduce",
        "xnor_reduce",
    ] {
        add_fn(subprogs, interner, &mut sl_misc, f, &[std_logic_vector], std_logic);
        add_fn(subprogs, interner, &mut sl_misc, f, &[std_ulogic_vector], std_ulogic);
    }
    let sl_misc_name = interner.intern_vhdl("std_logic_misc");
    pkgs.insert((ieee_lib, sl_misc_name), sl_misc);

    // --- ieee.numeric_std_unsigned / std_logic_unsigned ---
    let mut num_uns = PackageScope::default();
    add_fn(subprogs, interner, &mut num_uns, "to_integer", &[std_ulogic_vector], natural);
    add_fn(subprogs, interner, &mut num_uns, "to_stdlogicvector", &[natural, natural], std_logic_vector);
    add_fn(subprogs, interner, &mut num_uns, "to_stdlogicvector", &[natural, std_ulogic_vector], std_logic_vector);
    add_fn(subprogs, interner, &mut num_uns, "to_slv", &[natural, natural], std_logic_vector);
    add_fn(subprogs, interner, &mut num_uns, "to_slv", &[natural, std_ulogic_vector], std_logic_vector);
    add_fn(subprogs, interner, &mut num_uns, "to_std_logic_vector", &[natural, natural], std_logic_vector);
    add_fn(subprogs, interner, &mut num_uns, "to_std_logic_vector", &[natural, std_ulogic_vector], std_logic_vector);
    add_fn(subprogs, interner, &mut num_uns, "to_stdulogicvector", &[natural, natural], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "to_stdulogicvector", &[natural, std_ulogic_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "to_sulv", &[natural, natural], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "to_sulv", &[natural, std_ulogic_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "to_std_ulogic_vector", &[natural, natural], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "to_std_ulogic_vector", &[natural, std_ulogic_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "resize", &[std_ulogic_vector, natural], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "resize", &[std_ulogic_vector, std_ulogic_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "shift_left", &[std_ulogic_vector, natural], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "shift_right", &[std_ulogic_vector, natural], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "rotate_left", &[std_ulogic_vector, natural], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "rotate_right", &[std_ulogic_vector, natural], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "find_leftmost", &[std_ulogic_vector, std_ulogic], integer);
    add_fn(subprogs, interner, &mut num_uns, "find_rightmost", &[std_ulogic_vector, std_ulogic], integer);
    add_fn(subprogs, interner, &mut num_uns, "minimum", &[std_ulogic_vector, std_ulogic_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "maximum", &[std_ulogic_vector, std_ulogic_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "minimum", &[std_ulogic_vector, natural], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "minimum", &[natural, std_ulogic_vector], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "maximum", &[std_ulogic_vector, natural], std_ulogic_vector);
    add_fn(subprogs, interner, &mut num_uns, "maximum", &[natural, std_ulogic_vector], std_ulogic_vector);
    for op in ["\"?=\"", "\"?/=\"", "\"?<\"", "\"?<=\"", "\"?>\"", "\"?>=\""] {
        add_fn(subprogs, interner, &mut num_uns, op, &[std_ulogic_vector, natural], std_ulogic);
        add_fn(subprogs, interner, &mut num_uns, op, &[natural, std_ulogic_vector], std_ulogic);
    }
    for op in ["\"+\"", "\"-\"", "\"*\"", "\"/\"", "\"mod\"", "\"rem\""] {
        add_fn(subprogs, interner, &mut num_uns, op, &[std_ulogic_vector, std_ulogic_vector], std_ulogic_vector);
        add_fn(subprogs, interner, &mut num_uns, op, &[std_ulogic_vector, natural], std_ulogic_vector);
        add_fn(subprogs, interner, &mut num_uns, op, &[natural, std_ulogic_vector], std_ulogic_vector);
    }
    for op in ["\"+\"", "\"-\""] {
        add_fn(subprogs, interner, &mut num_uns, op, &[std_ulogic_vector, std_ulogic], std_ulogic_vector);
        add_fn(subprogs, interner, &mut num_uns, op, &[std_ulogic, std_ulogic_vector], std_ulogic_vector);
    }
    for op in ["\"=\"", "\"/=\"", "\"<\"", "\"<=\"", "\">\"", "\">=\""] {
        add_fn(subprogs, interner, &mut num_uns, op, &[std_ulogic_vector, natural], boolean);
        add_fn(subprogs, interner, &mut num_uns, op, &[natural, std_ulogic_vector], boolean);
    }
    let num_uns_name = interner.intern_vhdl("numeric_std_unsigned");
    pkgs.insert((ieee_lib, num_uns_name), num_uns.clone());
    // Legacy Synopsys `ieee.std_logic_arith`, `ieee.std_logic_unsigned`, `ieee.std_logic_signed`
    let mut sl_arith = num_uns;
    sl_arith.types.insert(interner.intern_vhdl("unsigned"), unsigned);
    sl_arith.types.insert(interner.intern_vhdl("signed"), signed);
    for ty in [integer, std_ulogic, std_ulogic_vector, unsigned, signed] {
        add_fn(subprogs, interner, &mut sl_arith, "conv_integer", &[ty], integer);
        add_fn(subprogs, interner, &mut sl_arith, "conv_std_logic_vector", &[ty, integer], std_logic_vector);
        add_fn(subprogs, interner, &mut sl_arith, "conv_unsigned", &[ty, integer], unsigned);
        add_fn(subprogs, interner, &mut sl_arith, "conv_signed", &[ty, integer], signed);
    }
    for ty in [std_ulogic_vector, unsigned, signed] {
        add_fn(subprogs, interner, &mut sl_arith, "shl", &[ty, std_ulogic_vector], ty);
        add_fn(subprogs, interner, &mut sl_arith, "shl", &[ty, unsigned], ty);
        add_fn(subprogs, interner, &mut sl_arith, "shr", &[ty, std_ulogic_vector], ty);
        add_fn(subprogs, interner, &mut sl_arith, "shr", &[ty, unsigned], ty);
    }
    add_fn(subprogs, interner, &mut sl_arith, "ext", &[std_ulogic_vector, integer], std_logic_vector);
    add_fn(subprogs, interner, &mut sl_arith, "sxt", &[std_ulogic_vector, integer], std_logic_vector);
    let sl_uns_name = interner.intern_vhdl("std_logic_unsigned");
    pkgs.insert((ieee_lib, sl_uns_name), sl_arith.clone());
    let sl_sgn_name = interner.intern_vhdl("std_logic_signed");
    pkgs.insert((ieee_lib, sl_sgn_name), sl_arith.clone());
    let sl_arith_name = interner.intern_vhdl("std_logic_arith");
    pkgs.insert((ieee_lib, sl_arith_name), sl_arith);

    // --- ieee.math_real ---
    let mut math_real = PackageScope::default();
    for c in [
        "math_e",
        "math_1_over_e",
        "math_pi",
        "math_2_pi",
        "math_1_over_pi",
        "math_pi_over_2",
        "math_pi_over_3",
        "math_pi_over_4",
        "math_3_pi_over_2",
        "math_log_of_2",
        "math_log_of_10",
        "math_log2_of_e",
        "math_log10_of_e",
        "math_sqrt_2",
        "math_1_over_sqrt_2",
        "math_sqrt_pi",
        "math_deg_to_rad",
        "math_rad_to_deg",
    ] {
        let sym = interner.intern_vhdl(c);
        math_real.objects.insert(sym, real);
        math_real.object_kinds.insert(sym, ObjectKind::Constant);
    }
    for f in [
        "sign", "ceil", "floor", "round", "trunc", "sqrt", "cbrt", "exp", "log", "log2", "log10",
        "sin", "cos", "tan", "arcsin", "arccos", "arctan", "sinh", "cosh", "tanh", "arcsinh",
        "arccosh", "arctanh",
    ] {
        add_fn(subprogs, interner, &mut math_real, f, &[real], real);
    }
    for f in ["realmax", "realmin", "fmod", "arctan", "log", "\"**\""] {
        add_fn(subprogs, interner, &mut math_real, f, &[real, real], real);
    }
    add_fn(subprogs, interner, &mut math_real, "\"**\"", &[integer, real], real);
    add_fn(subprogs, interner, &mut math_real, "log", &[integer, real], real);
    add_proc(
        subprogs,
        interner,
        &mut math_real,
        "uniform",
        &[positive, positive, real],
    );
    let math_real_name = interner.intern_vhdl("math_real");
    pkgs.insert((ieee_lib, math_real_name), math_real);

    // --- ieee.math_complex ---
    let mut math_complex = PackageScope::default();
    let re_sym = interner.intern_vhdl("re");
    let im_sym = interner.intern_vhdl("im");
    let mag_sym = interner.intern_vhdl("mag");
    let arg_sym = interner.intern_vhdl("arg");
    let complex_sym = interner.intern_vhdl("complex");
    let complex_ty = types.alloc(TypeKind::Record {
        name: complex_sym,
        fields: vec![(re_sym, real), (im_sym, real)],
    });
    math_complex.types.insert(complex_sym, complex_ty);
    math_complex
        .types
        .insert(interner.intern_vhdl("positive_real"), real);
    math_complex
        .types
        .insert(interner.intern_vhdl("principal_value"), real);
    let cpolar_sym = interner.intern_vhdl("complex_polar");
    let cpolar_ty = types.alloc(TypeKind::Record {
        name: cpolar_sym,
        fields: vec![(mag_sym, real), (arg_sym, real)],
    });
    math_complex.types.insert(cpolar_sym, cpolar_ty);
    for c in ["math_cbase_1", "math_cbase_j", "math_czero"] {
        let csym = interner.intern_vhdl(c);
        math_complex.objects.insert(csym, complex_ty);
        math_complex.object_kinds.insert(csym, ObjectKind::Constant);
    }
    add_fn(subprogs, interner, &mut math_complex, "cmplx", &[real], complex_ty);
    add_fn(
        subprogs,
        interner,
        &mut math_complex,
        "cmplx",
        &[real, real],
        complex_ty,
    );
    add_fn(
        subprogs,
        interner,
        &mut math_complex,
        "get_principal_value",
        &[real],
        real,
    );
    add_fn(
        subprogs,
        interner,
        &mut math_complex,
        "complex_to_polar",
        &[complex_ty],
        cpolar_ty,
    );
    add_fn(
        subprogs,
        interner,
        &mut math_complex,
        "polar_to_complex",
        &[cpolar_ty],
        complex_ty,
    );
    for ct in [complex_ty, cpolar_ty] {
        add_fn(subprogs, interner, &mut math_complex, "\"abs\"", &[ct], real);
        add_fn(subprogs, interner, &mut math_complex, "arg", &[ct], real);
        for f in [
            "\"-\"", "conj", "sqrt", "exp", "log", "log2", "log10", "sin", "cos", "sinh", "cosh",
        ] {
            add_fn(subprogs, interner, &mut math_complex, f, &[ct], ct);
        }
        add_fn(subprogs, interner, &mut math_complex, "log", &[ct, real], ct);
        for op in ["\"+\"", "\"-\"", "\"*\"", "\"/\""] {
            add_fn(subprogs, interner, &mut math_complex, op, &[ct, ct], ct);
            add_fn(subprogs, interner, &mut math_complex, op, &[real, ct], ct);
            add_fn(subprogs, interner, &mut math_complex, op, &[ct, real], ct);
        }
        for op in ["\"=\"", "\"/=\""] {
            add_fn(subprogs, interner, &mut math_complex, op, &[ct, ct], boolean);
        }
    }
    let math_complex_name = interner.intern_vhdl("math_complex");
    pkgs.insert((ieee_lib, math_complex_name), math_complex);

    // --- ieee.fixed_float_types ---
    let mut fft_pkg = PackageScope::default();
    let fixed_round_style = alloc_enum(
        types,
        interner,
        &mut fft_pkg,
        "fixed_round_style_type",
        &[EnumSpec::Id("fixed_round"), EnumSpec::Id("fixed_truncate")],
    );
    let fixed_overflow_style = alloc_enum(
        types,
        interner,
        &mut fft_pkg,
        "fixed_overflow_style_type",
        &[EnumSpec::Id("fixed_saturate"), EnumSpec::Id("fixed_wrap")],
    );
    let round_type = alloc_enum(
        types,
        interner,
        &mut fft_pkg,
        "round_type",
        &[
            EnumSpec::Id("round_nearest"),
            EnumSpec::Id("round_inf"),
            EnumSpec::Id("round_neginf"),
            EnumSpec::Id("round_zero"),
        ],
    );
    let fft_name = interner.intern_vhdl("fixed_float_types");
    pkgs.insert((ieee_lib, fft_name), fft_pkg);

    // --- ieee.fixed_pkg ---
    let mut fixed_pkg = PackageScope::default();
    let sfixed = alloc_unconstrained_array(
        types,
        interner,
        &mut fixed_pkg,
        "sfixed",
        integer,
        std_ulogic,
    );
    let ufixed = alloc_unconstrained_array(
        types,
        interner,
        &mut fixed_pkg,
        "ufixed",
        integer,
        std_ulogic,
    );
    fixed_pkg
        .types
        .insert(interner.intern_vhdl("fixed_round_style_type"), fixed_round_style);
    fixed_pkg.types.insert(
        interner.intern_vhdl("fixed_overflow_style_type"),
        fixed_overflow_style,
    );
    for (fx, sc) in [(sfixed, integer), (ufixed, natural)] {
        let to_fn = if fx == sfixed { "to_sfixed" } else { "to_ufixed" };
        add_fn(subprogs, interner, &mut fixed_pkg, to_fn, &[real, integer, integer], fx);
        add_fn(subprogs, interner, &mut fixed_pkg, to_fn, &[sc, integer, integer], fx);
        add_fn(subprogs, interner, &mut fixed_pkg, to_fn, &[std_logic_vector, integer, integer], fx);
        add_fn(subprogs, interner, &mut fixed_pkg, to_fn, &[real, fx], fx);
        add_fn(subprogs, interner, &mut fixed_pkg, "to_real", &[fx], real);
        add_fn(subprogs, interner, &mut fixed_pkg, "to_integer", &[fx], sc);
        add_fn(subprogs, interner, &mut fixed_pkg, "to_slv", &[fx], std_logic_vector);
        add_fn(subprogs, interner, &mut fixed_pkg, "to_sulv", &[fx], std_ulogic_vector);
        add_fn(subprogs, interner, &mut fixed_pkg, "to_signed", &[fx, natural], signed);
        add_fn(subprogs, interner, &mut fixed_pkg, "to_unsigned", &[fx, natural], unsigned);
        add_fn(subprogs, interner, &mut fixed_pkg, "resize", &[fx, integer, integer], fx);
        add_fn(subprogs, interner, &mut fixed_pkg, "resize", &[fx, fx], fx);
        add_fn(subprogs, interner, &mut fixed_pkg, "scalb", &[fx, integer], fx);
        for sfn in ["to_string", "to_bstring", "to_hstring", "to_ostring"] {
            add_fn(subprogs, interner, &mut fixed_pkg, sfn, &[fx], string);
        }
        for op in ["\"+\"", "\"-\"", "\"*\"", "\"/\""] {
            add_fn(subprogs, interner, &mut fixed_pkg, op, &[fx, fx], fx);
            add_fn(subprogs, interner, &mut fixed_pkg, op, &[fx, real], fx);
            add_fn(subprogs, interner, &mut fixed_pkg, op, &[real, fx], fx);
            add_fn(subprogs, interner, &mut fixed_pkg, op, &[fx, integer], fx);
            add_fn(subprogs, interner, &mut fixed_pkg, op, &[integer, fx], fx);
        }
        for op in ["\"=\"", "\"/=\"", "\"<\"", "\"<=\"", "\">\"", "\">=\""] {
            add_fn(subprogs, interner, &mut fixed_pkg, op, &[fx, fx], boolean);
            add_fn(subprogs, interner, &mut fixed_pkg, op, &[fx, real], boolean);
            add_fn(subprogs, interner, &mut fixed_pkg, op, &[real, fx], boolean);
            add_fn(subprogs, interner, &mut fixed_pkg, op, &[fx, integer], boolean);
            add_fn(subprogs, interner, &mut fixed_pkg, op, &[integer, fx], boolean);
        }
    }
    add_fn(subprogs, interner, &mut fixed_pkg, "\"-\"", &[sfixed], sfixed);
    add_fn(subprogs, interner, &mut fixed_pkg, "\"abs\"", &[sfixed], sfixed);
    let fixed_pkg_name = interner.intern_vhdl("fixed_pkg");
    pkgs.insert((ieee_lib, fixed_pkg_name), fixed_pkg);

    // --- ieee.float_pkg ---
    let mut float_pkg = PackageScope::default();
    let float_ty = alloc_unconstrained_array(
        types,
        interner,
        &mut float_pkg,
        "float",
        integer,
        std_ulogic,
    );
    let float32 = types.alloc(TypeKind::Array {
        name: interner.intern_vhdl("float32"),
        elem: std_ulogic,
        dims: vec![ArrayBound::Constrained {
            left: 8,
            dir: forkline_hir::Dir::Downto,
            right: -23,
        }],
    });
    let float64 = types.alloc(TypeKind::Array {
        name: interner.intern_vhdl("float64"),
        elem: std_ulogic,
        dims: vec![ArrayBound::Constrained {
            left: 11,
            dir: forkline_hir::Dir::Downto,
            right: -52,
        }],
    });
    let float16 = types.alloc(TypeKind::Array {
        name: interner.intern_vhdl("float16"),
        elem: std_ulogic,
        dims: vec![ArrayBound::Constrained {
            left: 5,
            dir: forkline_hir::Dir::Downto,
            right: -10,
        }],
    });
    let float128 = types.alloc(TypeKind::Array {
        name: interner.intern_vhdl("float128"),
        elem: std_ulogic,
        dims: vec![ArrayBound::Constrained {
            left: 15,
            dir: forkline_hir::Dir::Downto,
            right: -112,
        }],
    });
    float_pkg.types.insert(interner.intern_vhdl("float16"), float16);
    float_pkg.types.insert(interner.intern_vhdl("float32"), float32);
    float_pkg.types.insert(interner.intern_vhdl("float64"), float64);
    float_pkg.types.insert(interner.intern_vhdl("float128"), float128);
    float_pkg.types.insert(interner.intern_vhdl("round_type"), round_type);
    add_fn(subprogs, interner, &mut float_pkg, "to_float", &[real], float32);
    add_fn(subprogs, interner, &mut float_pkg, "to_float", &[real, float_ty], float_ty);
    add_fn(subprogs, interner, &mut float_pkg, "to_float", &[integer, float_ty], float_ty);
    add_fn(subprogs, interner, &mut float_pkg, "to_float", &[real, integer, integer], float_ty);
    add_fn(subprogs, interner, &mut float_pkg, "to_float", &[integer, integer, integer], float_ty);
    add_fn(subprogs, interner, &mut float_pkg, "to_float", &[std_logic_vector, integer, integer], float_ty);
    for fty in [float_ty, float16, float32, float64, float128] {
        for sfn in ["to_string", "to_bstring", "to_hstring", "to_ostring"] {
            add_fn(subprogs, interner, &mut float_pkg, sfn, &[fty], string);
        }
    }
    add_fn(subprogs, interner, &mut float_pkg, "to_real", &[float_ty], real);
    add_fn(subprogs, interner, &mut float_pkg, "to_real", &[float32], real);
    add_fn(subprogs, interner, &mut float_pkg, "to_real", &[float64], real);
    add_fn(subprogs, interner, &mut float_pkg, "to_integer", &[float_ty], integer);
    add_fn(subprogs, interner, &mut float_pkg, "to_slv", &[float_ty], std_logic_vector);
    add_fn(subprogs, interner, &mut float_pkg, "to_slv", &[float32], std_logic_vector);
    add_fn(subprogs, interner, &mut float_pkg, "to_slv", &[float64], std_logic_vector);
    add_fn(subprogs, interner, &mut float_pkg, "resize", &[float_ty, integer, integer], float_ty);
    for op in ["\"+\"", "\"-\"", "\"*\"", "\"/\""] {
        add_fn(subprogs, interner, &mut float_pkg, op, &[float_ty, float_ty], float_ty);
        add_fn(subprogs, interner, &mut float_pkg, op, &[float32, float32], float32);
        add_fn(subprogs, interner, &mut float_pkg, op, &[float64, float64], float64);
    }
    for op in ["\"=\"", "\"/=\"", "\"<\"", "\"<=\"", "\">\"", "\">=\""] {
        add_fn(subprogs, interner, &mut float_pkg, op, &[float_ty, float_ty], boolean);
        add_fn(subprogs, interner, &mut float_pkg, op, &[float32, float32], boolean);
        add_fn(subprogs, interner, &mut float_pkg, op, &[float64, float64], boolean);
    }
    add_fn(subprogs, interner, &mut float_pkg, "\"-\"", &[float_ty], float_ty);
    add_fn(subprogs, interner, &mut float_pkg, "\"abs\"", &[float_ty], float_ty);
    let float_pkg_name = interner.intern_vhdl("float_pkg");
    pkgs.insert((ieee_lib, float_pkg_name), float_pkg);

    // --- probe.probe_pkg (native Forkline probe intrinsics; overridden if user loads probe_pkg.vhd) ---
    let mut probe_pkg = PackageScope::default();
    add_fn(subprogs, interner, &mut probe_pkg, "f_handle", &[string], integer);
    add_fn(subprogs, interner, &mut probe_pkg, "f_require", &[string], integer);
    add_fn(subprogs, interner, &mut probe_pkg, "f_width", &[string], integer);
    add_fn(subprogs, interner, &mut probe_pkg, "f_read_int", &[string], integer);
    add_fn(subprogs, interner, &mut probe_pkg, "f_read_str", &[string], string);
    add_fn(subprogs, interner, &mut probe_pkg, "f_expect_count", &[], integer);
    add_fn(subprogs, interner, &mut probe_pkg, "f_glob_count", &[], integer);
    add_fn(subprogs, interner, &mut probe_pkg, "f_glob_start", &[string, string], integer);
    add_fn(subprogs, interner, &mut probe_pkg, "f_glob_start", &[string], integer);
    add_fn(subprogs, interner, &mut probe_pkg, "f_glob_name", &[integer], string);
    add_fn(subprogs, interner, &mut probe_pkg, "f_glob_path", &[integer], string);
    add_proc(subprogs, interner, &mut probe_pkg, "p_require", &[string]);
    add_proc(subprogs, interner, &mut probe_pkg, "p_release", &[string]);
    add_proc(subprogs, interner, &mut probe_pkg, "p_release_all", &[]);
    add_proc(subprogs, interner, &mut probe_pkg, "p_sync", &[]);
    add_proc(subprogs, interner, &mut probe_pkg, "p_dump_tree", &[]);
    add_proc(subprogs, interner, &mut probe_pkg, "p_expect_done", &[]);
    add_proc_with_opt(subprogs, interner, &mut probe_pkg, "p_set_release_on_fail", &[boolean], &[]);
    add_proc_with_opt(subprogs, interner, &mut probe_pkg, "p_release_on_fail", &[boolean], &[]);
    add_proc_with_opt(subprogs, interner, &mut probe_pkg, "p_fault_start", &[string], &[string]);
    add_proc_with_opt(subprogs, interner, &mut probe_pkg, "p_fault_end", &[], &[string]);
    add_proc_with_opt(subprogs, interner, &mut probe_pkg, "p_fault_report", &[], &[string]);
    add_proc(subprogs, interner, &mut probe_pkg, "p_force_bit", &[string, integer, std_ulogic]);
    for val_ty in [integer, std_ulogic, std_ulogic_vector, unsigned, signed, boolean, string] {
        add_proc(subprogs, interner, &mut probe_pkg, "p_force", &[string, val_ty]);
        add_proc(subprogs, interner, &mut probe_pkg, "p_deposit", &[string, val_ty]);
        add_proc(subprogs, interner, &mut probe_pkg, "p_force_for", &[string, val_ty, time]);
        add_proc_with_opt(subprogs, interner, &mut probe_pkg, "p_expect_eq", &[string, val_ty], &[string]);
        add_proc_with_opt(
            subprogs,
            interner,
            &mut probe_pkg,
            "p_wait_until_eq",
            &[string, val_ty, time],
            &[time, string],
        );
        add_proc(subprogs, interner, &mut probe_pkg, "p_expect_push", &[val_ty]);
        add_proc_with_opt(subprogs, interner, &mut probe_pkg, "p_expect_next", &[val_ty], &[string]);
    }
    let probe_lib = interner.intern_vhdl("probe");
    let probe_pkg_name = interner.intern_vhdl("probe_pkg");
    pkgs.insert((probe_lib, probe_pkg_name), probe_pkg);

    let builtins = BuiltinTypes {
        error,
        universal_int,
        universal_real,
        boolean,
        bit,
        character,
        severity_level,
        integer,
        natural,
        positive,
        real,
        time,
        delay_length,
        string,
        bit_vector,
        std_ulogic,
        std_logic,
        std_ulogic_vector,
        std_logic_vector,
        unsigned,
        signed,
        line,
        text,
        file_open_kind,
        file_open_status,
    };
    (builtins, pkgs)
}

enum EnumSpec {
    Id(&'static str),
    Ch(char),
}

fn alloc_enum(
    types: &mut TypeArena,
    interner: &mut SymbolInterner,
    pkg: &mut PackageScope,
    name: &str,
    specs: &[EnumSpec],
) -> TypeId {
    let sym = interner.intern_vhdl(name);
    let mut lits = Vec::with_capacity(specs.len());
    for s in specs {
        match *s {
            EnumSpec::Id(id) => {
                let lsym = interner.intern_vhdl(id);
                lits.push(EnumLit::Ident {
                    sym: lsym,
                    raw: id.to_owned(),
                });
            }
            EnumSpec::Ch(c) => lits.push(EnumLit::Char(c)),
        }
    }
    let tid = types.alloc(TypeKind::Enum {
        name: sym,
        lits: lits.clone(),
    });
    pkg.types.insert(sym, tid);
    for l in lits {
        match l {
            EnumLit::Ident { sym: ls, .. } => pkg.enum_lits.entry(ls).or_default().push(tid),
            EnumLit::Char(c) => pkg.char_lits.entry(c).or_default().push(tid),
        }
    }
    tid
}

fn alloc_unconstrained_array(
    types: &mut TypeArena,
    interner: &mut SymbolInterner,
    pkg: &mut PackageScope,
    name: &str,
    idx_ty: TypeId,
    elem: TypeId,
) -> TypeId {
    let sym = interner.intern_vhdl(name);
    let tid = types.alloc(TypeKind::Array {
        name: sym,
        elem,
        dims: vec![ArrayBound::Unconstrained(idx_ty)],
    });
    pkg.types.insert(sym, tid);
    tid
}

fn add_fn(
    subprogs: &mut Vec<SubprogSig>,
    interner: &mut SymbolInterner,
    pkg: &mut PackageScope,
    name: &str,
    params: &[TypeId],
    ret: TypeId,
) {
    let sym = interner.intern_vhdl(name);
    let id = SubprogId(subprogs.len() as u32);
    let p_sigs = params
        .iter()
        .enumerate()
        .map(|(i, &ty)| ParamSig {
            name: interner.intern_vhdl(&format!("p{i}")),
            ty,
            has_default: false,
        })
        .collect();
    subprogs.push(SubprogSig {
        id,
        kind: SubprogKind::Function,
        name: sym,
        params: p_sigs,
        ret: Some(ret),
        span: Span::DUMMY,
        is_builtin: true,
    });
    pkg.subprogs.entry(sym).or_default().push(id);
}

fn add_proc(
    subprogs: &mut Vec<SubprogSig>,
    interner: &mut SymbolInterner,
    pkg: &mut PackageScope,
    name: &str,
    params: &[TypeId],
) {
    add_proc_with_opt(subprogs, interner, pkg, name, params, &[]);
}

fn add_proc_with_opt(
    subprogs: &mut Vec<SubprogSig>,
    interner: &mut SymbolInterner,
    pkg: &mut PackageScope,
    name: &str,
    req: &[TypeId],
    opt: &[TypeId],
) {
    let sym = interner.intern_vhdl(name);
    let id = SubprogId(subprogs.len() as u32);
    let mut p_sigs = Vec::with_capacity(req.len() + opt.len());
    for (i, &ty) in req.iter().enumerate() {
        p_sigs.push(ParamSig {
            name: interner.intern_vhdl(&format!("p{i}")),
            ty,
            has_default: false,
        });
    }
    for (i, &ty) in opt.iter().enumerate() {
        p_sigs.push(ParamSig {
            name: interner.intern_vhdl(&format!("o{i}")),
            ty,
            has_default: true,
        });
    }
    subprogs.push(SubprogSig {
        id,
        kind: SubprogKind::Procedure,
        name: sym,
        params: p_sigs,
        ret: None,
        span: Span::DUMMY,
        is_builtin: true,
    });
    pkg.subprogs.entry(sym).or_default().push(id);
}

fn add_proc_named(
    subprogs: &mut Vec<SubprogSig>,
    interner: &mut SymbolInterner,
    pkg: &mut PackageScope,
    name: &str,
    req: &[(&str, TypeId)],
    opt: &[(&str, TypeId)],
) {
    let sym = interner.intern_vhdl(name);
    let id = SubprogId(subprogs.len() as u32);
    let mut p_sigs = Vec::with_capacity(req.len() + opt.len());
    for &(pname, ty) in req {
        p_sigs.push(ParamSig {
            name: interner.intern_vhdl(pname),
            ty,
            has_default: false,
        });
    }
    for &(pname, ty) in opt {
        p_sigs.push(ParamSig {
            name: interner.intern_vhdl(pname),
            ty,
            has_default: true,
        });
    }
    subprogs.push(SubprogSig {
        id,
        kind: SubprogKind::Procedure,
        name: sym,
        params: p_sigs,
        ret: None,
        span: Span::DUMMY,
        is_builtin: true,
    });
    pkg.subprogs.entry(sym).or_default().push(id);
}

fn add_fn_named(
    subprogs: &mut Vec<SubprogSig>,
    interner: &mut SymbolInterner,
    pkg: &mut PackageScope,
    name: &str,
    req: &[(&str, TypeId)],
    opt: &[(&str, TypeId)],
    ret: TypeId,
) {
    let sym = interner.intern_vhdl(name);
    let id = SubprogId(subprogs.len() as u32);
    let mut p_sigs = Vec::with_capacity(req.len() + opt.len());
    for &(pname, ty) in req {
        p_sigs.push(ParamSig {
            name: interner.intern_vhdl(pname),
            ty,
            has_default: false,
        });
    }
    for &(pname, ty) in opt {
        p_sigs.push(ParamSig {
            name: interner.intern_vhdl(pname),
            ty,
            has_default: true,
        });
    }
    subprogs.push(SubprogSig {
        id,
        kind: SubprogKind::Function,
        name: sym,
        params: p_sigs,
        ret: Some(ret),
        span: Span::DUMMY,
        is_builtin: true,
    });
    pkg.subprogs.entry(sym).or_default().push(id);
}
