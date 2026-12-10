# Checking commands

Run all commands from the repository root with the release in `lean-toolchain`.
The manifest pins Mathlib and every transitive Lean dependency. Python 3,
PyYAML and jsonschema are needed for the non-kernel metadata/evidence checks;
their actual checked versions are recorded in the outputs.

```sh
lake exe cache get
python3 scripts/verify.py
python3 scripts/verify_receipt.py
python3 scripts/generate_final_status.py
```

The runner executes and records these exact six stages:

```sh
python3 scripts/record_environment.py
lake build
lake env lean AxiomReport.lean
bash scripts/verify-comparator.sh
python3 scripts/audit_sources.py
python3 scripts/validate_metadata.py
```

The environment stage verifies each dependency's exact Git revision and
clean tracked source, confirms the Mathlib/project toolchain match, and
records executable hashes for Lean, Lake, leanexport, leanchecker, NanoDa
and con-ron. The complete build checks all 295 source modules, including
`PaperClaims.lean` with its eight additional block/variation axiom reports.
`AxiomReport.lean` prints the 52 selected reports explicitly.

The Comparator script raises the exporter stack resource limit and uses
the standard sandboxed `lake comparator --config verification/comparator.local.json`
path. It registers the pinned toolchain's bundled con-ron and NanoDa in
the temporary local configuration and preserves the exact three-axiom
allowlist. It does not use a custom exporter or pre-exported proof input.

Only Challenge contains intentional statement holes; Solution does not
import it. Source auditing checks every submitted Lean source for module
headers, size limits, proof holes, custom axioms and native-execution trust.
Metadata validation uses the saved upstream v0.4 schema offline and checks
the exact agreed title and sole human author.

`verification/run-receipt.json` records actual stage commands, exits,
timings, complete input hashes and output hashes. The runner compares the
entire static input set before and after the checks. The separate receipt
checker detects changed, added or removed inputs and changed evidence.
`verification/FINAL_STATUS.md` is generated only after these checks pass.

For a delivered upload folder, the additional read-only cleanliness check is:

```sh
python3 -B scripts/audit_sources.py --require-clean
```

This must be run on the upload copy after removing runtime caches created
by checking. Runtime builds belong outside the delivered source tree;
the committed verification logs are current checking evidence.
