# Agent Rules

Before editing code, read and follow the `# Agent Rules` for every affected
file and item. Recheck them before finishing.

Keep standard-library API and type identity checks in `rapx/src/def_ids`.
Prefer compiler lang items, diagnostic items and intrinsic identities. When
matching a method by name, also verify its owner. Keep MIR inference, call
effects and proof rules in their respective analysis, VM and proof modules.
Display names and user-supplied filters may still use strings.
