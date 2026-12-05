# Contributing

## Build

- Rust 1.94 or later is required (`rust-version = "1.94"`, edition 2024).
- There are no crates.io dependencies for the core engine. `cargo build`
  and `cargo test` work offline once the toolchain is installed.
- `cargo build --release -p forkline-cli` produces the `forkline` binary.
- `cargo test --workspace` runs the in-repo Rust tests.
- `scripts/verify_local.sh` (or `scripts/verify_local.ps1`) is the fuller
  local check. GHDL, Z3, and `fst2vcd` are optional.

If you run `rustfmt`, use the workspace edition (2024). The default
formatter edition will not match this tree.

## Scope

Please keep the core crates free of crates.io dependencies unless a
change is discussed first. Built-in `std` / `ieee` packages stay
clean-room Rust; do not import IEEE, NVC, or GHDL VHDL package sources.

Do not add NVC, GHDL, or VESTS suite files to the tree. Those suites
are cloned at test time. See [CONFORMANCE.md](CONFORMANCE.md).

There is no GitHub Actions CI on this repository at present. Checks are
run locally.

## License

By contributing, you agree that your contribution is licensed under the
same MIT OR Apache-2.0 terms as the rest of the project (see LICENSE).
