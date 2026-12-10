# Attribution and proof provenance

Matthew J. Colbrook is the sole author of this project and of the external
paper [*Destruction of absolutely continuous spectrum by square-integrable
perturbations*](https://doi.org/10.5281/zenodo.24412739), dated 21 November
2026. The paper supplies the mathematical construction and informal proof.
It is not distributed in this repository. AI-assisted formalization and
separate AI reviews are disclosed in `formalization.yaml` and `reviews/`.

The following are credits for reused source and mathematical proof
infrastructure. They do not designate additional project authors. Original
copyright, licence and author notices in those source files are retained.

## Pinned Mathlib

Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679` and is
distributed under Apache-2.0 by its contributors. Its actual proofs are
imported; no bibliographic statement is installed as an axiom.

| Reused proof infrastructure | Use |
|---|---|
| Matrix determinant, trace and finite multiplication identities | Exact physical transfer algebra |
| Euclidean matrix/CLM norm and determinant-one inverse machinery, including work by Hans Parshall and contributors | Actual Euclidean transfer norm |
| Real powers, logarithms, exponentials and summability | Every finite real exponent p>1 and exact decay/budget limits |
| Bochner integrals, Lp, test functions, absolute continuity and FTC | Genuine weak Sobolev domains and integral-equation transfers |
| Gronwall proofs, including Yury Kudryashov's work | Exact spatial exponential bounds |
| Jordan/trigonometric bounds by David Loeffler, Yaël Dillies, Bhavik Mehta and contributors | Exact gap margins and component geometry |
| Inverse-cosh identities by Yuval Filmus and contributors | Literal positive hyperbolic parameter |
| Matrix characteristic-polynomial/spectrum proofs by Mohanad Ahmed and contributors | Complete signed hyperbolic spectrum |
| Inverse-sine and real interval-volume theorems | Exact arcsine lengths and covers |
| `smoothTransition`, by Sébastien Gouëzel and Yury Kudryashov | Genuine smooth Bloch cutoffs |
| `ring`, `field_simp`, `norm_num`, `positivity`, `linarith`, `nlinarith`, finite case proofs | Kernel-checked exact arithmetic |

## Attributed proof ports

* Six modules under `ACInstability/Spectral/Vendor/` adapt mathematical proof
  bodies from [anderson-ac-lean4](https://github.com/cadamcat/anderson-ac-lean4/tree/51e7e5f40bbbe47e6be3f05eb0baac3081b12969),
  exact revision `51e7e5f40bbbe47e6be3f05eb0baac3081b12969`, Apache-2.0.
  Retained headers credit Kitware, Jon Crall and Claude Opus 5. Import paths,
  visibility and module organization are adapted to the pinned environment.
  Application-level resolvent and polynomial-moment arguments also adapt
  Yao Xu's proofs from this revision to ordinary bounded operators.
* The Cauchy/resolvent kernel and PVM foundations use attributed source from
  Adam Bornemann's [Spectra](https://github.com/adambornemann-glitch/Spectra/tree/8dbaaf6728d1342ae16acf79fd7eef7c59b37e63),
  exact revision `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`, Apache-2.0.
  The imported source headers identify the precise extracts.
* `Essential/{WeakCompact,Definitions,Weyl}.lean` port the genuine
  singular-sequence and compact-resolvent perturbation proofs from the same
  Spectra revision's `Spectra/SpectralTheory/Essential/{WeakCompact,Defs,Weyl}.lean`.
  The Apache-2.0 headers are retained. The interfaces are connected to the
  actual checked operator resolvents used here.
* `Essential/Spectrum.lean` adapts the normalized approximate-eigenvector
  argument from Spectra's `Spectra/Operator/WeylCriterion.lean` at that
  revision. Its bounded-below inverse argument adapts the attributed
  Hilbert6 `Unbounded/Spectrum.lean` proof to the checked real-parameter
  kernel/range-adjoint identities. The spectrum remains the genuine
  bounded-two-sided-inverse spectrum.
* Unbounded self-adjoint, closed-operator and Cayley-transform foundations
  under `ACInstability/Continuum/` adapt source from
  [hilbert6](https://github.com/hilbert6/hilbert6/tree/55a95a5601becacd418cd8d382593e004fbf8a29),
  exact revision `55a95a5601becacd418cd8d382593e004fbf8a29`, Apache-2.0.
  Retained source notices identify the extracts and their upstream authors.

These are source ports built against this project's pins. The donor
libraries' entire manifests are not additional dependencies.

## Project proofs

The explicit construction, actual half-line/bilateral operator realizations,
Sobolev traces and weak/classical bridges, measurable transfer IVPs,
Weyl vectors, common AC densities and moments, boundary comparisons,
essential-spectrum packets and isolated-eigenvalue results are proved in
this project using the imported infrastructure. The periodic extension
constructs the actual monodromies, bounded Bloch states and genuine weak-H2
packets, proves ordinary spectrum inclusion/exclusion, and establishes
uniform full-component gap geometry and the literal source formulas.

No Last–Simon, Kiselev–Last–Simon or Floquet citation is introduced as a
custom axiom. The historical exclusions are explicit in `RESULTS.md` and
`CLAIMS.md`. AI production and review credits are recorded as process
disclosures rather than project author fields. New project source and
scripts are distributed under the root Apache-2.0 licence.
