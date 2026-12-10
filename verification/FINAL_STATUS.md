# Final verification: 52 selected statements

All six checks passed against one unchanged set of 325 guarded inputs. The complete repository input set also passed a separate receipt check.

Theorem1.1 and Remark4.1 with the same actual potentials, all fixed boundaries and caps; essential bands and isolated finite eigenvalues; full general Lemmas2.1/2.2 and Proposition2.3; actual whole-line Floquet spectrum and gap components at every real energy; every-gap uniform geometry and adjacent-gap separation; literal C-infinity complex phase, arcsine and signed hyperbolic formulas; infinite products and spatial means. See RESULTS.md for exact domains and quantifiers. Historical results are excluded as listed below.

| Check | Actual exit | Seconds | Output |
|---|---:|---:|---|
| environment | 0 | 3.969 | [environment.log](environment.log) |
| lake-build | 0 | 11.756 | [lake-build.log](lake-build.log) |
| axioms | 0 | 14.749 | [axioms.log](axioms.log) |
| comparator | 0 | 701.927 | [comparator.log](comparator.log) |
| source-audit | 0 | 3.593 | [source-audit.json](source-audit.json) |
| metadata | 0 | 0.303 | [metadata.log](metadata.log) |

Strict Comparator accepted all 52 statements. con-ron accepted **65,954 declarations in `--verified` mode**; NanoDa and Lean's default kernel also accepted the solution. Actual output:

```text
con-ron: accepted 65954 declarations (--verified)
con-ron kernel accepts the solution
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
```

All 52 selected `#print axioms` reports are retained in [axioms.log](axioms.log). `period_succ` uses only `propext`; the other 51 use `propext`, `Classical.choice` and `Quot.sound`. No solution proof hole, unproved custom axiom or native-execution trust supports these results. Challenge has 52 intentional statement holes and is not imported by Solution.

Eight additional literal block and variation identities are built and axiom-audited by `PaperClaims.lean`; their actual reports are in [lake-build.log](lake-build.log).

Lean: `leanprover/lean4:v4.35.0`, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`; every transitive package is pinned in the manifest. [environment.log](environment.log) records executable hashes and dependency integrity. [metadata.log](metadata.log) records validator versions.

Actual complete commands from the project root:

```sh
python3 scripts/verify.py
python3 scripts/verify_receipt.py
python3 scripts/generate_final_status.py
```

Exact per-stage commands, times and input/output hashes are in [run-receipt.json](run-receipt.json). [COMMANDS.md](COMMANDS.md) records the environment. The receipt finished at `2026-12-10T10:30:29.368962+00:00`. [final-receipt-check.log](final-receipt-check.log) retains the separate receipt-check output.

Matthew J. Colbrook checked the translation from the manuscript to the Lean statements. Separate statement, proof and clarity reviews are **AI reviews**, with authorship exclusions and frozen hashes in [reviews/README.md](../reviews/README.md). Kernel checking and exported-proof replay are separate mechanical evidence.

The following were not verified or performed:

- Complete cited historical results C01-C07, including the external L1 stability theorem used in the sharpness interpretation.
- The complete external Last-Simon liminf characterization and original averaged-measure construction C08/C09; independent checked arguments prove the full paper-specific Lemmas2.1/2.2 and Proposition2.3.
- Nonmathematical declarations of the externally cited manuscript.
- Human peer review of the Lean proof implementations, public publication, Palomar registration and Palomar acceptance.

These generated reports do not amend any frozen statement, proof or review input.
