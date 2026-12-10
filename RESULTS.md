# Mathematical scope and conventions

The 52 statements in `comparator.json` preserve the paper's main theorem,
small-perturbation refinement and paper-specific supporting results.
`Challenge.lean` defines the ordinary mathematical interfaces independently
of the proof library. `Solution.lean` supplies the proofs.

## Counterexamples and caps

One common choice of lattice potentials v,w and continuum potentials V,W
precedes all exponent, boundary and cap quantifiers. The backgrounds and
perturbations are bounded, nonnegative and decay to zero. The perturbations
are nonincreasing, belong to every finite real ellp/Lp class p>1, and have
infinite nonnegative first mass. The backgrounds are not square integrable.

For every fixed separated self-adjoint left boundary, the background AC
support is (-2,2) in the lattice and (0,infinity) in the continuum, modulo
Lebesgue null sets. The full perturbation and every cap have empty AC support
on the entire real axis. The cap is the literal minimum with h_(J+3), with
the same backgrounds for every J. It agrees with the full perturbation on
the exact tail blocks, has supremum and total variation h_(J+3), and its
ordinary real lpNorm tends to zero for every fixed finite p>1. No uniformity
over the entire range of p is asserted. `PaperClaims.lean` additionally
checks the exact actual block sums, block integrals, positive-index
eVariation and absolute-increment series.

The continuum Dirichlet forms on the actual zero-trace first Sobolev domain
dominate the free form, with epsilon=1 and c=0. Form/operator pairing and
integrability are proved. This form comparison is specific to Dirichlet
boundaries. Spectral conclusions retain every fixed separated boundary.

For the same witnesses and all caps/boundaries, the genuine singular-sequence
essential spectra are [-2,2] and [0,infinity). Every ordinary spectral point
outside its closed band is an isolated eigenvalue with a nonzero
finite-dimensional eigenspace.

## General spectral criteria

The full stated Lemmas 2.1/2.2 and Proposition 2.3 hold for every bounded real
lattice potential and every bounded measurable real continuum potential.
There is no sign, decay, periodicity, unit-cell or assumed spectral-moment
restriction. Actual ordered-recursion and measurable integral-equation
fundamentals have determinant one and continuous energy dependence. Transfer
norms are the Euclidean induced operator norm.

Lemma 2.1 permits an energy-dependent transfer bound and a Lebesgue-a.e.
hypothesis on each measurable energy set. Lemma 2.2 chooses a finite measure,
real nonnegative integrable density and one finite positive moment constant
before all spatial endpoints. The density's positivity agrees with actual
AC support on the arbitrary compact interval, modulo null sets. Proposition
2.3 keeps the preselected ordered endpoint arrays, energy-dependent
successful adjacent index and exact growth-threshold/endpoint-count limit.
The transfer inverse is genuine. The continuum estimate uses the literal
D=1+essential_supremum(abs(V))+R and the exp(2D) unit-interval comparison;
the essential supremum is on the half-line and is independent of V(0).

## Periodic interpretation and quantitative gaps

For every positive height and natural period q>=2, the actual whole-line
Jacobi operator on complex ell2(Z) and weak-H2 Schrodinger operator on L2(R)
are self-adjoint. Their ordinary real spectra are exactly {E: |Delta(E)|<=1},
where Delta is half the trace of the literal matrix exponential/step
monodromy with q-1 free sites/units and one final barrier. Every real energy,
including E=0, E=lambda and parabolic band edges, is covered. Components
of the actual spectral complement equal the components of {|Delta|>1}.
The spectrum is failure of a bounded two-sided inverse, not a definition
manufactured from the discriminant.

Given any closed interval K in (-2,2), or in {E>0:sin(sqrt(E))!=0} in the
continuum, the proof chooses a larger regular compact interval K' and
positive constants delta,u,v,g,d,e and Q>=2 before height lambda, period q
and energy. For 0<lambda<delta and q>=Q, every actual gap meeting K has
a unique integer phase centre z in K'. Its full global component contains
[z-u*lambda/q,z+u*lambda/q] and is contained in
[z-v*lambda/q,z+v*lambda/q]. Throughout the inner interval, the actual
complex matrix spectrum contains an eigenvalue of modulus at least
exp(g*lambda). Adjacent phase centres in K' have separation d/q..e/q.
After shrinking delta to min(delta,d/(4v)), any point in one gap and any
point in the next are separated by d/(2q)..(e+d/2)/q.

The increasing discrete phase reverses the source's integer labels. The
continuum atan phase agrees with principal arg in the separately proved
uniform small-height right-half-plane neighborhood. Centres/windows need
not be contained in K itself; K' supplies the endpoint margins.

## Literal formulas

The continuum period half-trace formula in Section 3.2 assumes both
wavenumbers are nonzero. On the oscillatory domain of the paper these are
`k = sqrt(E)` and `h = sqrt(E - lambda)`, with `E > 0` and `E > lambda`.
At zero wavenumber the free equation is `u'' = 0` and its transfer over
length `t` is the shear with rows `(1, t)` and `(0, 1)`. The all-energy
Floquet statement uses the ODE transfer, including at these thresholds.

The bracketed normalized continuum factor, discrete phase correction and
complex amplitude have full joint C-infinity regularity on their natural
domains (E>0,lambda<E for the continuum; -2<E<2 for the discrete correction).
The exact complex-exponential and global principal-arg trace formulas,
z(E,0)=1, norm-square formula, compact-uniform convergence and local uniform
principal-argument regularity are proved. No analyticity assertion is added.

For every q>0, integer m and threshold epsilon in [0,1], the actual small-sine
set in [m*pi/q,(m+1)*pi/q) has measure 2*arcsin(epsilon)/q. The finite floor
cover of every closed interval and count <=q*(b-a)/pi+2 are proved.
For every real determinant-one 2x2 matrix with |Delta|>1, a positive gamma
satisfies cosh(gamma)=|Delta| and sinh(gamma)^2=Delta^2-1. The complete complex
spectrum is the signed pair sign(Delta)*exp(+-gamma). Every natural power
has Euclidean norm at least exp(gamma*r). The literal background product
is Multipliable, and the squared spatial means follow from the stated
pointwise bounds.

## Representation and exclusions

Natural coordinate n represents paper lattice site n+1; cap J represents
paper J+3. The Option boundary convention is stated in the Challenge. The
discrete endpoint case with a decoupled coordinate is reindexed explicitly.
Its finite-dimensional summand does not change the asserted AC/essential
conclusions. AC support is the positivity set of an RN density of a finite
maximal scalar spectral measure, modulo null sets. It is not topological
support or a transfer-boundedness surrogate. Actual normalized PVMs,
nonreal two-sided resolvents and both directions of graph identification
are proved. Continuum differential equations with discontinuous measurable
potentials hold almost everywhere on the actual weak Sobolev domains.

The full externally cited historical results C01-C09 in `CLAIMS.md` are
excluded, including the full Last-Simon liminf characterization and original
averaged-measure construction. Their needed paper-specific consequences have
independent checked proofs. The sharpness interpretation combines the
verified counterexample with the cited external L1 stability theorem.
The cover letter and nonmathematical manuscript declarations are excluded.

The manuscript is cited by DOI and is not distributed here. Independent
statement, proof and clarity reviews are labelled AI reviews. Actual
mechanical acceptance for the repository contents is recorded in
`verification/run-receipt.json` and `verification/FINAL_STATUS.md`.
Matthew J. Colbrook checked the original manuscript-to-Lean translation.
The [review index](reviews/README.md) records the subsequent AI review of
the half-trace correction.
