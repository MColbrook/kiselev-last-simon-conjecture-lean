# Independent AI repository review

Reviewer: OpenAI Codex, `spectral_proofs`. This is an AI review of the current
upload repository, independent of its final packaging and documentation
assembly. Earlier mathematical foundations authored by this reviewer are
excluded from claims of independent author review; the separate proof review
records its own exclusions. **The source preservation, mathematical scope,
documentation and clean layout are approved.**

The repository consistently uses the title **Counterexamples to the
Kiselev–Last–Simon Conjecture for General Backgrounds**, with **Matthew J.
Colbrook** as sole project author and responsible maintainer. AI development
and review are disclosed as process contributions. Reused source retains its
upstream copyright, licence and author notices; those credits are distinguished
from project authorship.

Matthew J. Colbrook confirmed that he checked the translation from the
manuscript to the Lean statements. README, RESULTS, metadata, review guidance
and the generated-status wording consistently record this human check of
statement fidelity. They distinguish it from the separately labelled AI
reviews and mechanical kernel/exported-proof checks, and do not claim human
peer review of the Lean proof implementations.

The exact local import closure from `ACInstability`, `Challenge`, `Solution`,
`AxiomReport` and `PaperClaims` contains all **295 submitted Lean modules**.
There are no missing local imports or unreachable leftover library files.
All **294 pre-existing modules preserve their complete Lean code**, after
excluding comments, standalone diagnostic `#print`/`#check` commands, blank
lines and newline/trailing-space differences. No type, definition, statement
or tactic text was normalized away. `PaperClaims` is the sole new module;
it imports and prints eight principal axiom reports for the actual block
integral and positive-index discrete variation identities. This retains
paper-specific claims that were outside the four original entry-point imports.

The **52 selected statements** and **75-claim inventory** retain the complete
paper-specific scope: the common counterexample and caps in both models,
all finite real exponents and fixed boundaries, actual AC/essential/discrete
spectral meanings, general bounded-potential spectral criteria, literal
Euclidean bounds, whole-line Floquet theory at every real energy, uniform
every-gap geometry and the exact phase/arcsine/hyperbolic/product/mean
assertions. The documents state the indexing conventions and the precise
historical C01–C09 exclusions. They distinguish actual spectral conclusions
from supporting matrix/measure inequalities, and distinguish AI review,
kernel checking and independent exported-proof checking.

README, RESULTS, metadata, numerical notes, checking commands, attribution
and review guidance were read for fidelity and clarity. Lean 4.35.0 and the
immutable Mathlib/transitive pins are retained. The metadata names the sole
project author and exact agreed title. Exact numerical inequalities use
proof-producing arithmetic and analytic theorems. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted; statement holes are confined
to the unimported Challenge. The verification workflow validates metadata
offline against the saved schema.

The delivered tree contains no manuscript or cover letter, old version,
research archive, build object, cache, source symlink or Git checkout.
Only production proofs, current documentation, checking scripts/schema and
current review/evidence files are retained. No GitHub interaction was used
for this review. Local documentation links resolve within the repository;
the generated final-status link is completed by the checking run.

The exact current source hashes are in
[`proof-sources.json`](../verification/proof-sources.json). This review's
machine-readable checks and reviewed input hashes are in
[`repository-review.json`](../verification/repository-review.json), including
closure/count checks, link checks, cleanliness findings and authorship
limitations. The review does not preclaim a pending mechanical run: actual
acceptance belongs to the current six-stage outputs and successful unchanged-input
receipt, followed by the separate receipt checker. The recorded human check
concerns statement translation; no human peer review of the Lean proof
implementations, public upload or Palomar acceptance is asserted.
