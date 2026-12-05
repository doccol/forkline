use std::collections::BTreeMap;

use forkline_base::Json;

use crate::model::ElaboratedDesign;

/// Export an [`ElaboratedDesign`] in the exact JSON contract consumed by an external
/// probe tool's `StaticModel` (`scripts/probe_cone.py`), plus forkline's flat-arena layout metadata.
pub fn to_static_model_json(design: &ElaboratedDesign) -> Json {
    // 1. instances: { path: entity }
    let mut inst_entries = Vec::new();
    for inst in &design.instances {
        if !inst.is_generate_scope {
            inst_entries.push((inst.path.clone(), Json::from(inst.entity_name.clone())));
        }
    }

    // 2. ports: { entity: { port_name: { mode, width, line } } }
    let mut ports_by_entity: BTreeMap<String, Vec<(String, Json)>> = BTreeMap::new();
    for inst in &design.instances {
        if inst.is_generate_scope || ports_by_entity.contains_key(&inst.entity_name) {
            continue;
        }
        let mut p_entries = Vec::new();
        for p in &inst.ports {
            p_entries.push((
                p.name.clone(),
                Json::obj(vec![
                    ("mode", Json::from(p.mode.as_str())),
                    (
                        "width",
                        match p.width {
                            Some(w) => Json::from(w),
                            None => Json::Null,
                        },
                    ),
                    ("line", Json::from(p.line)),
                ]),
            ));
        }
        ports_by_entity.insert(inst.entity_name.clone(), p_entries);
    }
    let ports_json = Json::Object(
        ports_by_entity
            .into_iter()
            .map(|(e, ps)| (e, Json::Object(ps)))
            .collect(),
    );

    // 3. drivers: [ Assign ]
    let drivers_json = Json::Array(
        design
            .drivers
            .iter()
            .map(|d| {
                Json::obj(vec![
                    ("target_path", Json::from(d.target_path.clone())),
                    ("target", Json::from(d.target_local.clone())),
                    (
                        "field",
                        d.field.clone().map(Json::from).unwrap_or(Json::Null),
                    ),
                    ("file", Json::from(d.file.clone())),
                    ("line", Json::from(d.line)),
                    (
                        "rhs",
                        Json::Array(d.rhs.iter().cloned().map(Json::from).collect()),
                    ),
                    (
                        "cond",
                        Json::Array(d.cond.iter().cloned().map(Json::from).collect()),
                    ),
                    ("seq", Json::from(d.seq)),
                    ("clk", d.clk.clone().map(Json::from).unwrap_or(Json::Null)),
                    ("edge", d.edge.clone().map(Json::from).unwrap_or(Json::Null)),
                    (
                        "areset",
                        d.areset.clone().map(Json::from).unwrap_or(Json::Null),
                    ),
                    ("proc", Json::from(d.proc_name.clone())),
                    ("kind", Json::from(d.kind)),
                    (
                        "value",
                        d.value.clone().map(Json::from).unwrap_or(Json::Null),
                    ),
                    (
                        "case",
                        Json::Array(d.case_alts.iter().cloned().map(Json::from).collect()),
                    ),
                    (
                        "ops",
                        Json::Array(d.ops.iter().cloned().map(Json::from).collect()),
                    ),
                    ("indexed", Json::from(d.indexed)),
                ])
            })
            .collect(),
    );

    // 4. fsms: [ { entity, instance, signal, path, states, transitions, file, line } ]
    let fsms_json = Json::Array(
        design
            .fsms
            .iter()
            .map(|f| {
                Json::obj(vec![
                    ("entity", Json::from(f.entity.clone())),
                    ("instance", Json::from(f.instance_path.clone())),
                    ("signal", Json::from(f.signal.clone())),
                    ("path", Json::from(f.signal_path.clone())),
                    (
                        "states",
                        Json::Array(f.states.iter().cloned().map(Json::from).collect()),
                    ),
                    (
                        "transitions",
                        Json::Array(
                            f.transitions
                                .iter()
                                .map(|t| {
                                    Json::obj(vec![
                                        ("from", Json::from(t.from.clone())),
                                        ("to", Json::from(t.to.clone())),
                                        ("line", Json::from(t.line)),
                                    ])
                                })
                                .collect(),
                        ),
                    ),
                    ("file", Json::from(f.file.clone())),
                    ("line", Json::from(f.line)),
                ])
            })
            .collect(),
    );

    // 5. connections: { net: [nets_read] }
    let mut conn_sorted: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (k, v) in &design.connections {
        let mut uniq = v.clone();
        uniq.sort();
        uniq.dedup();
        conn_sorted.insert(k.clone(), uniq);
    }
    let conns_json = Json::Object(
        conn_sorted
            .into_iter()
            .map(|(k, v)| (k, Json::Array(v.into_iter().map(Json::from).collect())))
            .collect(),
    );

    // 6. signals: flat-arena signal inventory (with exact state_offset/state_bytes for Milestone 2)
    let sigs_json = Json::Array(
        design
            .signals
            .iter()
            .map(|s| {
                Json::obj(vec![
                    ("id", Json::from(s.id.0)),
                    ("path", Json::from(s.path.clone())),
                    ("name", Json::from(s.display_name.clone())),
                    ("is_port", Json::from(s.is_port)),
                    (
                        "width",
                        s.width.map(Json::from).unwrap_or(Json::Null),
                    ),
                    ("state_offset", Json::from(s.state_offset)),
                    ("state_bytes", Json::from(s.state_bytes)),
                ])
            })
            .collect(),
    );

    Json::obj(vec![
        ("provider", Json::from("forkline")),
        ("top", Json::from(design.top_name.clone())),
        ("state_bytes", Json::from(design.total_state_bytes)),
        ("instances", Json::Object(inst_entries)),
        ("ports", ports_json),
        ("drivers", drivers_json),
        ("fsms", fsms_json),
        ("connections", conns_json),
        ("signals", sigs_json),
    ])
}
