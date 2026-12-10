# Source claim and assumption inventory

This AI-prepared inventory records the domains, assumptions, constants and conclusions of the external paper by Matthew J. Colbrook, DOI 10.5281/zenodo.24412739 (21 November 2026). Source line references identify the version used for statement review; the manuscript is not distributed in this repository. All 75 claim identifiers are accounted for. The paper-specific assertions are proved; the full externally cited historical results C01-C09 remain contextual exclusions. See RESULTS.md for the formal scope, reviews/ for the independent AI reviews and verification/FINAL_STATUS.md for the actual checking outcome.

## Conventions and full intended result

| ID | Source lines | Domain, hypotheses and exact content |
|---|---:|---|
| D01 | 185–193 | Discrete half-line is the positive integers `{1,2,…}`. Real bounded potential `v`. `J_v` acts on complex `ℓ²(ℕ₊)` by `(J_v u)_n=u_(n-1)+u_(n+1)+v(n)u_n`, with unit off-diagonal coefficients and Dirichlet condition `u_0=0`. It is a bounded self-adjoint operator. A zero-based Lean representation must shift site indices explicitly. |
| D02 | 185–193 | Continuum half-line is `(0,∞)`, with endpoint `0`. Real bounded potentials are understood to be measurable (otherwise the operator and integrals need not exist). `H_V=-d²/dx²+V` on complex `L²(0,∞)`, with Dirichlet domain `H²(0,∞)∩H¹_0(0,∞)`. The construction uses specified right-continuous representatives on `[0,∞)`. |
| D03 | 194–201 | For self-adjoint `A`, `ρ_A` is a scalar spectral measure of maximal spectral type, `f_A` is the Radon–Nikodym density of its absolutely continuous part, and `Σ_ac(A)={E∈ℝ : f_A(E)>0}`. All set equalities involving `Σ_ac` are modulo Lebesgue-null sets. They do not assert equality with the closed topological spectrum or pure absolute continuity of the entire spectral measure. |
| D04 | 200–201 | `|B|` means Lebesgue measure on the real energy axis. `L^p` uses Lebesgue measure on the spatial half-line; `ℓ^p` uses counting measure on positive integer sites. The statement “every p>1” includes all finite real exponents; boundedness separately supplies `L∞/ℓ∞` membership. |
| T01 | 203–210 | Theorem 1.1(i): there exist the same bounded nonnegative sequences `v,w:ℕ₊→ℝ`, both tending to `0` at infinity, such that `Σ_ac(J_v)=(-2,2)` and `Σ_ac(J_(v+w))=∅` modulo null sets. `w` is nonincreasing, belongs to `ℓ^p` for every real `p>1`, and `Σ_n w(n)=+∞`. The potential cannot depend on `p`. |
| T02 | 212–220 | Theorem 1.1(ii): there exist the same bounded nonnegative measurable functions `V,W:[0,∞)→ℝ`, tending pointwise uniformly in the tail to `0`, such that `Σ_ac(H_V)=(0,∞)` and `Σ_ac(H_(V+W))=∅` modulo null sets. `W` is nonincreasing, belongs to every `L^p`, `p>1`, and has infinite nonnegative integral. With Dirichlet conditions both quadratic forms dominate the free form of `H_0`. |
| T03 | 222–223 | The spectral-support conclusions in T01 and T02 hold for every fixed self-adjoint left endpoint boundary condition. The constructed potentials do not change with that condition. Equality modulo null sets may be understood separately for each boundary condition; the source does not assert pointwise equality of chosen density representatives simultaneously in the condition. The form-domination clause is specifically Dirichlet. |
| T04 | 231–236 | Combining T02 with the cited `L¹` stability theorem gives sharpness of exponent `1` in this scale for general backgrounds satisfying a lower form bound, even under a nonincreasing perturbation. Here the lower bound is `ε=1`, `c=0`. |
| T05 | 241–243, 650–651 | The constructed background transfer matrices are bounded in spatial position for Lebesgue-almost every energy in the open free band, in each model. This is a stronger intermediate property than mere full absolutely continuous support. |
| T06 | 721–729 | Remark 4.1: for the fixed backgrounds use `W_J=min(W,h_J)`, `w_J=min(w,h_J)`, integer `J≥3`. They remain nonnegative nonincreasing decaying perturbations destroying the entire absolutely continuous support; equal the original perturbation on every block `j≥J`; have supremum norm and total variation exactly `h_J→0`; and tend to zero in `L^p`/`ℓ^p` for each fixed `p>1`. Their non-`L¹`/non-`ℓ¹` property also follows from tail agreement. One sequence works for all these exponents. |

## Introductory quantitative geometry

| ID | Source lines | Domain, hypotheses and exact content |
|---|---:|---|
| I01 | 250–265 | For a periodic cell of length q with one barrier of height lambda, fix an interior compact energy interval where the barrier opens gaps to first order: inside (-2,2) in the lattice, and inside {E>0 : sin(sqrt(E))≠0} in the continuum. Uniformly for sufficiently small lambda>0 and sufficiently large natural q, nearby gaps have spacing of order 1/q; each gap has a portion of width comparable to lambda/q on which the one-period spectral radius is at least exp(c*lambda). Positive constants and thresholds depend on the fixed regular interval, not on the subsequent height, period or energy. A precise component version uses a slightly enlarged regular interval and applies to every actual whole-line gap component meeting the inner interval; it has a unique phase center, inner and outer windows of radii u*lambda/q and v*lambda/q, actual complex eigenvalue growth, and adjacent-center spacing d/q..e/q. The remaining introductory bounded-power/bad-set/background conclusions are detailed in P08 and A01–A05. |

## Cited context and standard inputs

This table preserves source attributions independently of proof status.
C01–C07 and the complete external Last–Simon statements C08/C09 remain cited
context. The paper-specific Floquet, product, essential-spectrum, boundary
and cap applications C10–C14 have actual checked proofs in this package;
the full stated Lemmas2.1/2.2 and Proposition2.3 also have independent proofs.

These are external mathematical inputs or context, not proofs supplied by this paper. A complete kernel proof may reuse a proved Lean theorem with attribution; a citation, new axiom, assumption, or structure field is not a proof of the cited theorem.

| ID | Source lines | Claim and attribution |
|---|---:|---|
| C01 | 159, 171–174 | Square-integrable perturbations preserve the essential support of the free discrete and continuum absolutely continuous spectrum: Deift–Killip, 1999, Theorem 1. |
| C02 | 175 | Corresponding preservation for periodic continuum backgrounds: Killip, 2002. |
| C03 | 176–177 | Periodic Jacobi preservation follows from Kaluzhny–Shamis, 2012, square-summable variation theorem. |
| C04 | 178–183 | Kiselev–Last–Simon conjectured `L²` stability for general backgrounds with a continuum lower form bound (remark after their Theorem 1.6); discrete wording is in Last, 2007, Conjecture 1.7, and Damanik–Li–You–Zhou, 2023, §1.1. The paper asserts T01/T02 disprove that conjecture. |
| C05 | 226–230 | `ℓ¹` perturbations preserve discrete absolutely continuous support; continuum `L¹` preservation holds if both operators dominate `εH_0-c` in quadratic forms for some `ε>0`, `c∈ℝ`: Kiselev–Last–Simon, 2003, Theorem 1.6. |
| C06 | 238–241 | Independent centred discrete diagonal random perturbations with summable variances almost surely preserve absolutely continuous support on energies with bounded background transfers: Breuer–Last, 2007, Corollary 1.2. |
| C07 | 245–248 | Last, 2007, Theorem 1.4, constructs a decaying discrete background and decaying bounded-variation perturbation destroying full absolutely continuous support, using monotone energy shifts into periodic gaps. The present construction adapts that mechanism. |
| C08 | 303–315 | Last–Simon, 1999, Theorem 1.1, Theorem 3.2, Proposition 3.3: the set of energies with finite lower limit of spatial means of squared transfer norm equals `Σ_ac` modulo null sets. Continuum translation `U↦U+C`, `E↦E+C` reduces bounded real `U` to nonnegative `U`. |
| C09 | 339–349 | Last–Simon, proof of Proposition 3.3, provides an absolutely continuous measure equivalent to the absolutely continuous spectral measure, with pointwise-in-position discrete moment bound (3.9D) and uniformly bounded length-two spatially averaged continuum moment (3.9C). This input is essential, not an ordinary finite-dimensional matrix lemma. |
| C10 | 485–486 | Floquet theory: spectral gaps of a real periodic one-dimensional operator are the connected components of `{E: |Δ_(λ,q)(E)|>1}`. |
| C11 | 636–649 | First Borel–Cantelli lemma and convergence of products with summable positive increments are used to obtain background transfer bounds. |
| C12 | 655–661, 708–711 | Compact perturbations preserve essential spectrum; decaying bounded discrete diagonal operators are compact; compactly supported bounded multiplication composed with free continuum resolvent is compact by local Sobolev compactness; tail truncations converge in operator norm. Outside free essential spectrum only isolated eigenvalues of finite multiplicity remain. |
| C13 | 716–718 | Absolutely continuous supports are independent of fixed self-adjoint left endpoint boundary condition: Kiselev–Last–Simon, Theorem 1.1(ii). |
| C14 | 726–728 | Dominated convergence for each fixed `p>1` proves vanishing norms of capped perturbations. |

## Transfer matrices and spectral reduction

| ID | Source lines | Assumptions, definitions and conclusion |
|---|---:|---|
| S01 | 271–287 | Discrete `T_U(n,E)=A_(U(n))(E)…A_(U(1))(E)`, with `A_u(E)=[[E-u,-1],[1,0]]`, sends `(u_1,u_0)` to `(u_(n+1),u_n)`. Continuum `T'_U=[[0,1],[U(x)-E,0]]T_U` sends `(u(0),u'(0))` to `(u(x),u'(x))`. For merely measurable `U`, the derivative equation is interpreted almost everywhere and solutions are absolutely continuous. |
| S02 | 288–292 | `T_U(0,E)=I₂`; relative transfer from `a` to `b` is `T_U(b,E)T_U(a,E)^(-1)`; for real energy, determinant is `1`, from the step determinant or the Wronskian. Norm is the Euclidean induced operator norm, not entrywise maximum/Frobenius norm. |
| S03 | 291–295 | Equation (2.1): for all `B∈SL(2,ℝ)`, `‖B⁻¹‖=‖B‖`. Justification: two singular values have product `1`. The dimension-two and Euclidean norm qualifications matter. |
| S04 | 297–316 | Lemma 2.1: real bounded potential `U`, measurable energy set `B`, and `sup_x‖T_U(x,E)‖<∞` for Lebesgue-almost every `E∈B` imply `|B\Σ_ac(A_U)|=0`. Spatial `x` is a nonnegative integer in the discrete model and real `x≥0` in the continuum. A bound may depend on energy. |
| S05 | 304–315 | Spatial means in S04 are `N⁻¹Σ_(n=1)^N‖T_U(n,E)‖²` and `L⁻¹∫_0^L‖T_U(x,E)‖²dx`. Pointwise spatial boundedness bounds each mean. |
| S06 | 323–336 | Lemma 2.2: for bounded real `U` and compact real interval `I`, there exists a finite measure `ν=h(E)dE` on `I` whose density-positivity set equals `Σ_ac(A_U)∩I` modulo null sets, and a finite uniform bound `sup_(x≥0)∫_I‖T_U(x,E)‖²dν(E)<∞`. Spatial domain differs as in S04. The measure and bound may depend on `U,I`; they cannot depend on the subsequently chosen endpoint index. |
| S07 | 345–359 | In the continuum S06 uses the averaged bound C09. Set `D=1+‖U‖∞+sup_(E∈I)|E|`. Grönwall gives `‖T_U(x,E)T_U(y,E)⁻¹‖≤exp(D|x-y|)` for `x,y≥0`, `E∈I`. Consequently `‖T_U(x,E)‖²≤exp(2D)∫_x^(x+1)‖T_U(y,E)‖²dy`; use the length-two averaged estimate centred at `z=x+1≥1`. |
| S08 | 362–374 | Proposition 2.3: same `U,I`; each `j` has endpoints `0≤x_(j,0)<…<x_(j,m_j)` (integers for lattice), `M_j>0`; every `E∈I` has some `s<m_j` with relative transfer norm at least `M_j`. If `M_j/(m_j+1)→+∞`, then `|Σ_ac(A_U)∩I|=0`. Endpoints are independent of energy; the selected `s` may depend on energy. |
| S09 | 377–383 | By submultiplicativity, S03, and `2ab≤a²+b²`, the growth hypothesis implies `2M_j≤‖T(x_(j,s),E)‖²+‖T(x_(j,s+1),E)‖²≤Σ_(ℓ=0)^m_j‖T(x_(j,ℓ),E)‖²`. |
| S10 | 384–388 | Integration against the fixed measure in S06 gives `2M_jν(I)≤C(m_j+1)`, with finite `C` independent of `j`; growth forces `ν(I)=0`, hence the claimed Lebesgue-null absolutely continuous support through positivity of its density. |

## One-period algebra, uniform estimates and gap growth

| ID | Source lines | Assumptions, constants and conclusion |
|---|---:|---|
| P01 | 393–399 | Integer period `q≥2`, height `λ>0`. Discrete cell has `q-1` zero sites followed by one `λ` site. Continuum cell is `0` on `[0,q-1)` and `λ` on `[q-1,q)`. `P_(λ,q)(E)` is the full-period transfer in the relevant model. |
| P02 | 402–403 | `R_θ` is counterclockwise rotation in `ℝ²`; `J=R_(π/2)`. The sign convention must agree with S01. |
| P03 | 405–412 | Lemma 3.1: `N∈SL(2,ℝ)`, `sin θ≠0`, `‖N-R_θ‖≤ε`, `η=2ε/|sin θ|<1`. Then `sup_(r∈ℤ)‖N^r‖≤sqrt((1+η)/(1-η))`. The distance hypothesis forces `ε≥0`; it should be explicit or inferred formally. Negative as well as positive powers are included. |
| P04 | 414–424 | Let `τ=tr(N)/2`, `G=-J(N-τI₂)/sin θ`. `G` is symmetric because `N-τI₂` is traceless; `NᵀJN=J`; `NᵀGN=G`; at `N=R_θ`, `G=I₂`; `|τ-cos θ|≤ε`; `‖G-I₂‖≤η`; and `(1-η)‖v‖²≤vᵀGv≤(1+η)‖v‖²`. Every integer power preserves this positive form, proving P03. |
| P05 | 427–438 | Discrete: `E=2cos k`, `0<k<π`; `A(E)=[[E,-1],[1,0]]`; `S(E)=[[cos k,-sin k],[1,0]]`. `P=A(E-λ)A(E)^(q-1)`, `S⁻¹A(E)S=R_k`, and equation (3.1) is `S⁻¹PS=[[1,0],[λ/sin k,1]]R_(qk)`. |
| P06 | 440–454 | Continuum: `E=k²`, `k>0`, `λ<E`, `κ=sqrt(E-λ)`. Free transfer `F_k(t)=[[cos(kt),sin(kt)/k],[-k sin(kt),cos(kt)]]` for real `t`. `P=F_κ(1)F_k(q-1)`. `S=diag(1,-k)` gives `S⁻¹F_k(t)S=R_(kt)` and (3.2) `S⁻¹PS=[S⁻¹F_κ(1)F_k(-1)S]R_(qk)`. Bracketed term is `I₂` at `λ=0` and smooth for `E>λ`. |
| P07 | 456–469 | For each compact interval `K` inside `(-2,2)` (discrete) or `(0,∞)` (continuum), there exist `C_K<∞` and `λ₀(K)>0` such that, for all `E∈K`, `0<λ<λ₀`, and all integers `q≥2`, equation (3.3) is `‖S(E)⁻¹P_(λ,q)(E)S(E)-R_(qk(E))‖≤C_Kλ`. Constants do not depend on `q`. All initial partial-cell transfers have norm at most `1+C_Kλ` in these same coordinates; in the continuum barrier part this uses a uniform estimate for `0≤t≤1`. |
| P08 | 470–475 | Under P07 and `|sin(qk(E))|≥sqrt λ`, all integer powers obey equation (3.4): `sup_(r∈ℤ)‖S(E)⁻¹P_(λ,q)(E)^rS(E)‖≤1+C_K sqrt λ`, after adjusting constants and sufficiently-small threshold. The same energy-dependent basis is used for every period and block. |
| P09 | 478–486 | Gap domains are `G_d=(-2,2)` and `G_c=(0,∞)\{(nπ)²:n≥1}`. Continuum exceptions are zeros of `sin sqrt(E)` within the positive half-line. `Δ_(λ,q)=tr(P_(λ,q))/2`. Floquet gap characterisation C10. |
| P10 | 487–497 | Half trace `Δ=a_λ(E)cos ψ_(λ,q)(E)`, `ψ=qk+β_λ`, `a_λ>0`. Discrete formulas: `Δ=cos(qk)-λ sin(qk)/(2sin k)`; `a_λ²=1+λ²/(4sin²k)`; `β_λ=arctan(λ/(2sin k))`. |
| P11 | 498–511 | On the oscillatory domain `E>0` and `E>λ`, the wavenumbers `k=√E` and `κ=√(E-λ)` are positive. Continuum `b=(k/κ+κ/k)/2`; `Δ=cos(k(q-1))cos κ-b sin(k(q-1))sin κ=Re(exp(iqk)z_λ)`, where `z_λ=exp(-ik)(cos κ+i b sin κ)`; `β_λ=arg z_λ`; `a_λ²=|z_λ|²=1+λ²sin²κ/(4k²κ²)`. |
| P12 | 512–515 | On each compact subinterval of `(0,∞)`, `z_λ→1` uniformly as `λ→0`; hence the principal argument supplies a smooth `β_λ(E)` in both variables for sufficiently small `λ`. |
| P13 | 517–530 | Lemma 3.2: for each compact interval `K⊂G_d` or `K⊂G_c`, there exist `c_K,C_K,b_K>0`, a small threshold `λ₀>0`, and a large integer threshold `q₀`, such that for every `0<λ<λ₀`, integer `q≥q₀`, and `E∈K`, `c_Kq≤|ψ'_(λ,q)(E)|≤C_Kq`. If `dist(ψ_(λ,q)(E),πℤ)≤b_Kλ`, then every positive integer `r` has `‖P_(λ,q)(E)^r‖≥exp(c_Krλ)`. Thresholds and constants can be chosen uniformly on `K`. |
| P14 | 532–545 | `|k'|` has positive lower and finite upper bounds on `K`; `|β'_λ|` is uniformly bounded up to `λ=0`. For some `A_K>0`, `a_λ²≥1+A_Kλ²`. In the continuum this uses `min_K|sin k|>0`. For `δ=dist(ψ,πℤ)`, `Δ²≥(1+A_Kλ²)(1-δ²)`. Choose sufficiently small `b_K` and `λ₀` to get `Δ²≥1+(A_K/2)λ²`. |
| P15 | 546–550 | The real determinant-one cell then has eigenvalue moduli `exp(±γ)`, `γ>0`, with `sinh²γ=Δ²-1`. Reducing `c_K` gives `γ≥c_Kλ`. Spectral radius bounds operator norm from below, yielding P13. |

## Explicit construction, sizes and integrability

| ID | Source lines | Definitions and claimed consequences |
|---|---:|---|
| B01 | 556–561 | For every integer `j≥3`: `λ_j=2^(-j)`, `q_j=2^(j²)`, `m_j=4^j`, `L_j=m_jq_j`, `d_j=j/(m_jq_j)`. These are positive; `q_j,m_j,L_j` are positive integers. |
| B02 | 562–567 | Each block contains `m_j` steps of length `L_j`, each containing `m_j` periods. Block length is `m_jL_j=m_j²q_j=16^j 2^(j²)`. `X_3=0`, `X_(j+1)=X_j+m_jL_j`. The increasing integer endpoints tend to infinity, so half-open blocks partition `[0,∞)`. |
| B03 | 563–566 | Exact identities `q_jm_jd_j=j` and `m_jλ_j=2^j`. The phase displacement across a single step has scale `q_jd_j=j4^(-j)=o(λ_j)`; across the whole step range scale `j`. |
| B04 | 567–572 | For `x∈[X_j,X_(j+1))`, `V(x)=λ_j Σ_(ℓ=1)^(m_j²)1_[X_j+ℓq_j-1,X_j+ℓq_j)(x)`. Barrier intervals have length `1`, are disjoint, and sit at the end of each integer cell. |
| B05 | 573–577 | For integers `0≤s<m_j` and `x∈[X_j+sL_j,X_j+(s+1)L_j)`, `W(x)=(m_j-s)d_j`. Half-open convention fixes pointwise endpoint values and gives a right-continuous representative. |
| B06 | 578–581 | `V,W` are constant on each `[n-1,n)` for positive integer `n`; define `v(n)=V(n-1)`, `w(n)=W(n-1)`. This is the exact relationship between continuum and discrete potentials; it also transfers masses, real `p` powers, and variation identities. |
| B07 | 585–589 | In block `j`, `0≤V≤λ_j`; `W` decreases by `d_j` through the values `h_j=m_jd_j=j/q_j,…,d_j`. The maximum `h_j` is attained on the first step. |
| B08 | 590–593 | `q_(j+1)=2m_jq_j`; `d_j=2j/q_(j+1)≥(j+1)/q_(j+1)=h_(j+1)` for `j≥3` (indeed `j≥1`). Thus `W,w` are nonincreasing across and within blocks. All four potentials are bounded, nonnegative and tend to zero at infinity. |
| B09 | 594–600 | For every fixed real `p>1`, `∫_[X_j,X_(j+1))W(x)^p dx≤m_j²q_j(j/q_j)^p=j^p16^j2^(-(p-1)j²)`. The series over `j≥3` converges for each such `p`, proving `W∈L^p` and `w∈ℓ^p`. The equality is a bound on the block cost, not an exact cost formula for general `p`. |
| B10 | 600–607 | Exact nonnegative block mass: `∫_[X_j,X_(j+1))W=L_jd_jΣ_(s=1)^m_j s=j m_j(m_j+1)/2`. These masses force total integral and discrete sum `+∞`, so `W,w` do not belong to `L¹/ℓ¹`. |
| B11 | 607–610 | Total variation on the half-line is `Var(W)=h_3=3/512`; same discrete variation `Σ_(n≥1)|w(n+1)-w(n)|=h_3`. It telescopes because of global monotonicity and zero tail limit. |
| B12 | 612–614 | Exact background squared block mass: `∫_[X_j,X_(j+1))V²=m_j²λ_j²=4^j`; equal to the discrete sum on the corresponding sites. Hence `V∉L²` and `v∉ℓ²`. This is compatible with pointwise decay. |
| B13 | 614–616 | For every `u∈H¹_0(0,∞)`, nonnegative `V,W` imply `∫(|u'|²+V|u|²)≥∫|u'|²` and `∫(|u'|²+(V+W)|u|²)≥∫|u'|²`. The form domain is unchanged because the potentials are bounded. |

## Spectral application to the explicit potentials

| ID | Source lines | Hypotheses, uniformities and conclusion |
|---|---:|---|
| A01 | 621–627 | Fix compact interval `K` inside the open free band; use model-specific `k(E),S(E)` from P05/P06. Define measurable `B_j={E∈K:|sin(q_jk(E))|<sqrt λ_j}`. |
| A02 | 628–635 | In the `k` variable each full period of `|sin(q_jk)|` has bad-set length `2q_j⁻¹arcsin(sqrt λ_j)`; `k(K)` meets at most `q_j|k(K)|/π+2` periods; `|dE/dk|` is uniformly bounded on this interval. Hence `|B_j|≤C_Ksqrt λ_j` with `C_K` independent of `j`. |
| A03 | 636–640 | `Σ_(j≥3)sqrt λ_j<∞`. Borel–Cantelli yields only finitely many bad blocks for Lebesgue-almost every `E∈K`; P08 bounds every integer cell power by `1+C_Ksqrt λ_j` for all later blocks. The starting block can depend on `E`. |
| A04 | 641–651 | Complete-block and partial-block products use the same conjugating basis `S(E)`. Initial finitely many blocks contribute a finite energy-dependent factor; the final partial period contributes a uniform factor from P07; the infinite product `∏(1+C_Ksqrt λ_j)` converges. Thus `sup_x‖T_V(x,E)‖<∞` (and `sup_n‖T_v(n,E)‖<∞`) almost everywhere on `K`. |
| A05 | 653–665 | Countable compact exhaustion and S04 give full absolutely continuous support in the open free bands. Compactness C12 bounds it above by the free essential spectra, whose endpoints are null. Therefore T01/T02's background equalities hold modulo null sets. |
| A06 | 670–677 | For compact interval `K⊂G_d/G_c`, choose compact interval `K'` in the same open set with `K⊂int K'`. All energies `E-(m_j-s)d_j` and intervening intervals lie in `K'` for all sufficiently large `j`, uniformly in `E∈K`, since `h_j→0`. |
| A07 | 678–688 | Nonzero continuous phase derivative has constant sign on interval `K'`. The phase difference between `E-m_jd_j` and `E-d_j` is at least `c q_j(m_j-1)d_j=cj(1-1/m_j)>π` for all large `j`. Adjacent phase values differ by at most `Cq_jd_j=Cj4^(-j)=o(λ_j)`. Constants depend only on `K'`. |
| A08 | 689–697 | Some adjacent phase values bracket a multiple of `π`; one sampled phase is within `o(λ_j)` of that multiple, uniformly on `K`. Therefore some `s<m_j` has `‖P_(λ_j,q_j)(E-(m_j-s)d_j)^m_j‖≥exp(a m_jλ_j)=exp(a2^j)` for a fixed `a>0` depending only on `K'`. |
| A09 | 699–703 | Let energy-independent `x_(j,s)=X_j+sL_j`, `0≤s≤m_j`. On a step, adding constant perturbation `(m_j-s)d_j` is exactly an energy shift, and there are precisely `m_j` cells. Thus the matrix in A08 is the actual perturbed relative transfer between successive endpoints. Since `exp(a2^j)/(m_j+1)→+∞`, S08 excludes absolutely continuous spectrum on `K`. |
| A10 | 703–715 | A countable family of compact intervals covers `G_d/G_c`; omitted free-band endpoints and continuum energies `(nπ)²` form a Lebesgue-null set. Perturbed potentials still decay, so C12 leaves only isolated finite-multiplicity eigenvalues outside the closed free bands; these contribute no absolutely continuous measure. Hence both perturbed `Σ_ac` are null. |
| A11 | 716–718 | C13 extends the spectral-support assertions to every fixed left self-adjoint boundary condition. This does not establish Dirichlet form dominance for arbitrary Robin conditions. |
| A12 | 722–728 | For `J≥3`, capping at `h_J` leaves all blocks `j≥J` untouched. Relative transfer growth and energy-independent endpoints on those blocks are unchanged, so S08 applies even though the preceding potential has changed. The capped supremum and total variation equal `h_J`. For each fixed `p>1`, `min(W,h_J)^p≤W^p`, pointwise limit is zero, and dominated convergence gives the norm limit; discrete case is the same under counting measure. |

## Explicit constants, dependencies and quantifier safeguards

* Fixed numerical choices are `j≥3`, `λ_j=2^-j`, `q_j=2^(j²)`, `m_j=4^j`, `L_j=m_jq_j`, `d_j=j/(m_jq_j)`, `h_j=j/q_j`, `X_3=0`, and the exponent coefficients `16^j`, `4^j`, `2^j`. In particular `q_3=512`, `m_3=64`, `L_3=32768`, `h_3=3/512`, `d_3=3/32768`, first block length `2097152`, first perturbation block mass `6240`, and first background squared block mass `64`. These values are exact arithmetic, not numerical evidence for spectral conclusions.
* `D` in S07 depends on `U,I`; the moment bound `C` depends on `U,I`; it is uniform in position and endpoint index. The measure `ν` also depends on `U,I`.
* `C_K`, `c_K`, `b_K`, `A_K`, and small/large thresholds may change when passing to a later estimate and depend on the fixed compact energy interval and model. They must remain independent of `q`, `r`, `j`, and `E` wherever uniform estimates use them. The growth constant `a` depends only on the enlarged compact interval `K'` and model.
* Energy shifts range from `E-h_j` to `E-d_j`, not to `E`; this explains the factor `1-1/m_j` in A07. The final omitted zero shift is unnecessary but must not be silently inserted into the sampled set.
* Bounds for all powers in the background argument use the same Euclidean norm after the same conjugation for a fixed energy. Replacing this by an arbitrary equivalent norm can alter the constants and destroy the summable product unless the conjugation is handled explicitly.
* Cited external results, operator construction, equivalence of spectral measures, null-set arguments, and integral identities are substantive proof obligations. Proving only B01–B13 is not a formal verification of Theorem 1.1; proving an implication that assumes C08/C09/C12/C13 is conditional and must be labelled as such.

## Completed proof coverage and checking

All 75 claim identifiers, including I01, are accounted for. The paper-specific assertions have actual operator, spectral and construction proofs. The 52 selected declarations include the main theorem, refinement, general criteria, whole-line Floquet, smooth phase identities, exact arcsine/hyperbolic formulas and uniform every-gap geometry. PaperClaims.lean additionally checks the literal block and variation identities. The externally cited historical results C01-C09 remain contextual exclusions. RESULTS.md gives the precise formal scope. Separate labelled AI reviews record current source hashes. Actual checking commands, outputs and the complete unchanged-input receipt are under verification/.
