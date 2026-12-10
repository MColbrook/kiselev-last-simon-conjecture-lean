# Counterexamples to the Kiselev–Last–Simon Conjecture for General Backgrounds

**Author: Matthew J. Colbrook.**

This Lean development formalizes the discrete and continuum counterexamples
in [*Destruction of absolutely continuous spectrum by square-integrable
perturbations*](https://doi.org/10.5281/zenodo.24412739).
The conjecture asks whether square-integrable perturbations preserve the
essential support of absolutely continuous spectrum for general backgrounds.
The constructed bounded, nonnegative, decaying backgrounds have full free
AC support, while nonnegative nonincreasing perturbations in every finite
real Lp/ellp class with p>1 destroy the entire AC spectrum. One capped
sequence works for the same backgrounds, with every fixed-p norm,
supremum norm and total variation tending to zero. Both models and every
fixed separated self-adjoint left boundary are covered.

The development also proves the actual essential bands, the stated general
spectral criteria, whole-line periodic Floquet theory, quantitative geometry
of every gap meeting a compact regular interval, and the literal complex
phase, arcsine and hyperbolic formulas. [RESULTS.md](RESULTS.md) states the
exact scope and conventions. [CLAIMS.md](CLAIMS.md) inventories all 75 source
claims, assumptions, domains, constants and conclusions. The paper is cited
externally and is not included in this repository.

The audience is researchers in spectral theory and mathematical physics,
particularly stability of absolutely continuous spectrum for one-dimensional
Schrodinger and Jacobi operators, and formalized analysis.

## Statements and proofs

[Challenge.lean](Challenge.lean) is the separately reviewed, Mathlib-only
statement file. [Solution.lean](Solution.lean) proves all 52 declarations
selected by [comparator.json](comparator.json), using the ordinary operator
graphs and spectral notions defined in the Challenge. Solution does not
import Challenge. Its intentional statement holes do not support any proof.
[AxiomReport.lean](AxiomReport.lean) prints every selected transitive axiom
report. [PaperClaims.lean](PaperClaims.lean) checks additional literal block
integral and variation identities.

Only `propext`, `Classical.choice` and `Quot.sound`, or a subset, are permitted.
There is no solution `sorry`, unproved custom axiom or native-execution trust.
Exact bounds are proved by kernel-checked arithmetic and analysis, without
floating-point experiments or external numerical oracles.

## Reproduce the checks

Lean is pinned to **leanprover/lean4:v4.35.0**, compiler commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib is pinned to
`56a005855ea17e0b0958f73ec801ae140b0a1679`; all transitive revisions are in
[lake-manifest.json](lake-manifest.json). The repository root is the Lean
project root. On Linux, with this toolchain and Python 3 with PyYAML and
jsonschema installed:

```sh
lake exe cache get
python3 scripts/verify.py
python3 scripts/verify_receipt.py
python3 scripts/generate_final_status.py
```

The six-stage run checks dependency integrity and executable hashes, the
complete Lake build, all selected axiom reports, strict Comparator with
independent exported-proof kernels, all source files and the metadata.
The receipt guards the complete submitted source, documentation and review
input set, including added or removed files. Actual commands, outputs,
timings and hashes are in [verification/](verification/).
[verification/FINAL_STATUS.md](verification/FINAL_STATUS.md) summarizes the
current run; the receipt checker must succeed for the files being assessed.
Python validator versions are recorded in the metadata output.

## Provenance and review

Matthew J. Colbrook is the sole project author and responsible maintainer.
He checked the original translation from the manuscript to the Lean statements.
AI-assisted proof development and independent AI reviews are disclosed in
[formalization.yaml](formalization.yaml) and [reviews/](reviews/). These
reviews are explicitly AI reviews. Kernel checking and independent proof
replay provide separate mechanical evidence.

[ATTRIBUTION.md](ATTRIBUTION.md) identifies reused proofs, exact upstream
revisions and retained copyright notices. Those credits identify the
provenance of reused source and do not designate additional project authors.
The project is licensed under [Apache-2.0](LICENSE).

The full cited historical results C01-C09 remain contextual exclusions;
the paper-specific consequences used here have independent checked proofs.
The human statement-translation check is distinct from peer review of the
Lean proof implementations. No Palomar registration or acceptance is claimed.
