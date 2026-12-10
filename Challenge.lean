module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Order.Interval.Finset.Floor

/-!
# Counterexamples to the Kiselev–Last–Simon conjecture for general backgrounds

Separately reviewed statement interface. The selected declarations cover
the supporting claims and the main spectral statement, which asserts the
full discrete and continuum results for the same nonnegative decaying unit-cell
potentials, every fixed self-adjoint left boundary, and one capped sequence
converging to zero for every fixed real exponent p>1.

The spectral interfaces use actual complex ℓ²/L² graphs, compact smooth weak
 derivatives, explicit Sobolev boundary traces and genuine PVMs characterized
by all nonreal two-sided resolvents. AC support is positivity of a finite
maximal scalar measure's Lebesgue Radon–Nikodym density, modulo null sets.
No transfer-boundedness surrogate, supplied AC predicate, or main conclusion
is an assumption. Quadratic form comparison is Dirichlet only, ε=1,c=0.

Only canonical Mathlib modules are imported. The pure interface definitions
are duplicated literally in proof-side SubmissionDefinitions.lean because
Palomar forbids project-specific imports in a Challenge's transitive closure.
Intentional statement holes belong only to this Challenge and must be
proved without sorryAx or additional axioms in the separate Solution.
-/

public noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace ACInstability

/-- The integer period length `q_j = 2^(j²)`. -/
@[expose] def period (j : ℕ) : ℕ := 2 ^ (j * j)

/-- The integer number `m_j = 4^j` of steps, and of periods per step. -/
@[expose] def stepCount (j : ℕ) : ℕ := 4 ^ j

/-- The height `λ_j = 2^(-j)` of the one-unit background barrier. -/
@[expose] def barrierHeight (j : ℕ) : ℝ := 1 / (2 : ℝ) ^ j

/-- The integer length `L_j = m_j q_j` of a perturbation step. -/
@[expose] def stepLength (j : ℕ) : ℕ := stepCount j * period j

/-- The drop `d_j = j/(m_j q_j)` between successive perturbation steps. -/
@[expose] def stepDrop (j : ℕ) : ℝ := (j : ℝ) / (stepLength j : ℝ)

/-- The largest value `h_j = j/q_j` of the perturbation on block `j`. -/
@[expose] def height (j : ℕ) : ℝ := (j : ℝ) / (period j : ℝ)

/-- The right side of `eq:lp-cost`, with an arbitrary real exponent. -/
@[expose] def lpCost (p : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) ^ p * (16 : ℝ) ^ j * (2 : ℝ) ^ (-(p - 1) * (j : ℝ) ^ 2)

/-- The elementary bound obtained by multiplying the block length by its
maximal perturbation value to the power `p`. -/
@[expose] def blockBudget (p : ℝ) (j : ℕ) : ℝ :=
  (stepCount j : ℝ) ^ 2 * (period j : ℝ) * height j ^ p

/-- Anticlockwise rotation on the Euclidean plane. -/
@[expose] def rotation (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

/-- One free discrete transfer step at energy `E`, acting on `(u₁,u₀)`. -/
@[expose] def discreteFree (E : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E, -1; 1, 0]

/-- The energy-dependent basis in equation `eq:discrete-normalisation`. -/
@[expose] def discreteBasis (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos k, -Real.sin k; 1, 0]

/-- The lower triangular unit shear. -/
@[expose] def shear (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; a, 1]

/-- The free continuum transfer over distance `t` with nonzero wavenumber `k`.
At `k = 0` the physical transfer has upper-right entry `t`. -/
@[expose] def continuumFree (k t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (k*t), Real.sin (k*t)/k; -k*Real.sin (k*t), Real.cos (k*t)]

/-- The continuum basis `diag(1,-k)` in equation `eq:continuum-normalisation`. -/
@[expose] def continuumBasis (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -k]

/-- The symmetric matrix `-J(N - (tr N)/2 I)`, for `N = !![a,b;c,d]`.
Dividing this by `sin θ` gives the metric used in Lemma 3.1. -/
@[expose] def invariantForm (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c, (d-a)/((2:ℕ):ℝ); (d-a)/((2:ℕ):ℝ), -b]

namespace Verified

/-- The integer identity used to compare the last step of a block with the next. -/
theorem period_succ (j : ℕ) : period (j + 1) = 2 * stepCount j * period j := by
  sorry

/-- Equation `eq:amplitude`; cancellation is justified by positive lengths. -/
theorem stepCount_mul_stepDrop (j : ℕ) :
    (stepCount j : ℝ) * stepDrop j = height j := by
  sorry

/-- An exact expression for the final value on a block. -/
theorem stepDrop_eq_next_period (j : ℕ) :
    stepDrop j = 2 * (j : ℝ) / (period (j + 1) : ℝ) := by
  sorry

/-- The cross-block monotonicity inequality; it already holds for `j ≥ 1`. -/
theorem next_height_le_stepDrop (j : ℕ) (hj : 1 ≤ j) :
    height (j + 1) ≤ stepDrop j := by
  sorry

/-- For physical step indices `0 ≤ s < m_j` the step lies between zero and
`h_j`. The natural subtraction extends this statement by zero for `s ≥ m_j`. -/
theorem step_value_bounds (j s : ℕ) :
    0 ≤ ((stepCount j - s : ℕ) : ℝ) * stepDrop j ∧
      ((stepCount j - s : ℕ) : ℝ) * stepDrop j ≤ height j := by
  sorry

/-- One step length times its decrement is precisely the block index. -/
theorem stepLength_mul_stepDrop (j : ℕ) :
    (stepLength j : ℝ) * stepDrop j = j := by
  sorry

/-- The exact parameter product giving hyperbolic growth in the paper. -/
theorem stepCount_mul_barrierHeight (j : ℕ) :
    (stepCount j : ℝ) * barrierHeight j = (2 : ℝ) ^ j := by
  sorry

/-- The parameter identity `m_j² λ_j² = 4^j` corresponding to the paper's
background squared cost. The identity alone does not calculate an integral. -/
theorem background_squared_block_cost (j : ℕ) :
    (stepCount j : ℝ) ^ 2 * barrierHeight j ^ 2 = (4 : ℝ) ^ j := by
  sorry

/-- The finite weighted sum corresponding to all constant perturbation steps
in one block, enumerated from the smallest to the largest height. The actual
identification with a potential's integral or lattice sum is separate. -/
theorem perturbation_block_mass (j : ℕ) :
    (stepLength j : ℝ) *
        (∑ s ∈ Finset.range (stepCount j), ((s : ℝ) + 1) * stepDrop j) =
      (j : ℝ) * stepCount j * (stepCount j + 1) / 2 := by
  sorry

/-- The first-block perturbation height is the exact rational `3/512`. -/
theorem height_three : height 3 = 3 / 512 := by
  sorry

/-- Supporting statement; source context is recorded in CLAIMS.md. -/
theorem lpCost_nonneg (p : ℝ) (j : ℕ) : 0 ≤ lpCost p j := by
  sorry

/-- The algebraic equality of the two right-hand expressions in `eq:lp-cost`.
It is valid for every real exponent, independently of series convergence. -/
theorem blockBudget_eq_lpCost (p : ℝ) (j : ℕ) : blockBudget p j = lpCost p j := by
  sorry

/-- A finite block's weighted real-power sum is bounded by `eq:lp-cost`.
This is the sum over physical step heights `(m_j-s)d_j`; identifying it with
an actual continuum integral or lattice potential requires a separate proof. -/
theorem finite_step_cost_le_budget (p : ℝ) (hp : 0 ≤ p) (j : ℕ) :
    (stepLength j : ℝ) *
        (∑ s ∈ Finset.range (stepCount j),
          (((stepCount j - s : ℕ) : ℝ) * stepDrop j) ^ p) ≤ lpCost p j := by
  sorry

/-- The exact Gaussian upper-budget series in the paper converges for every
real `p > 1`. This parameter-budget series bounds the actual potential
integrals through the PotentialsLp lemmas. Its tail is compared with
Mathlib's checked exponential series `Real.summable_exp_neg_nat`. -/
theorem lpCost_summable (p : ℝ) (hp : 1 < p) : Summable (lpCost p) := by
  sorry

/-- The finite real-power step costs themselves are summable for every real
`p > 1`, by the exact parameter budget and a nonnegative comparison. -/
theorem finite_step_cost_summable (p : ℝ) (hp : 1 < p) :
    Summable (fun j : ℕ => (stepLength j : ℝ) *
      (∑ s ∈ Finset.range (stepCount j),
        (((stepCount j - s : ℕ) : ℝ) * stepDrop j) ^ p)) := by
  sorry

/-- The barrier heights tend to zero. -/
theorem barrierHeight_tendsto_zero :
    Filter.Tendsto barrierHeight Filter.atTop (nhds 0) := by
  sorry

/-- The maximal perturbation block heights `j/2^(j²)` tend to zero. -/
theorem height_tendsto_zero :
    Filter.Tendsto height Filter.atTop (nhds 0) := by
  sorry

/-- The phase step, divided by the barrier height, tends to zero:
`(j/4^j)/λ_j = j/2^j → 0`. -/
theorem phase_step_relative_tendsto_zero :
    Filter.Tendsto (fun j : ℕ => ((j : ℝ) / (stepCount j : ℝ)) / barrierHeight j)
      Filter.atTop (nhds 0) := by
  sorry

/-- Mathlib's Pythagorean identity proves the rotation determinant exactly. -/
theorem rotation_det (t : ℝ) : (rotation t).det = 1 := by
  sorry

/-- Supporting statement; source context is recorded in CLAIMS.md. -/
theorem discreteFree_det (E : ℝ) : (discreteFree E).det = 1 := by
  sorry

/-- Supporting statement; source context is recorded in CLAIMS.md. -/
theorem discreteBasis_det (k : ℝ) : (discreteBasis k).det = Real.sin k := by
  sorry

/-- Free discrete conjugacy, without hiding an inverse/nonzero determinant. -/
theorem discrete_free_conjugacy (k : ℝ) :
    discreteFree (2 * Real.cos k) * discreteBasis k =
      discreteBasis k * rotation k := by
  sorry

/-- The barrier shear identity underlying the discrete normalisation formula. -/
theorem discrete_barrier_conjugacy (k l : ℝ) (hk : Real.sin k ≠ 0) :
    discreteFree (2 * Real.cos k - l) * discreteBasis k =
      discreteBasis k * shear (l / Real.sin k) * rotation k := by
  sorry

/-- Exact half-trace of the normalised discrete period. -/
theorem shear_rotation_half_trace (a t : ℝ) :
    (Matrix.trace (shear a * rotation t)) / 2 =
      Real.cos t - (a/2) * Real.sin t := by
  sorry

/-- The determinant of the explicit continuum solution matrix. -/
theorem continuumFree_det (k t : ℝ) (hk : k ≠ 0) : (continuumFree k t).det = 1 := by
  sorry

/-- Free continuum conjugacy with the paper's negative second basis vector. -/
theorem continuum_free_conjugacy (k t : ℝ) (hk : k ≠ 0) :
    continuumFree k t * continuumBasis k = continuumBasis k * rotation (k*t) := by
  sorry

/-- Half-trace in Section 3.2 for nonzero free and barrier wavenumbers. -/
theorem continuum_period_half_trace (k h t : ℝ) (hk : k ≠ 0) (hh : h ≠ 0) :
    Matrix.trace (continuumFree h 1 * continuumFree k t) / 2 =
      Real.cos (k*t) * Real.cos h -
        ((k/h + h/k)/2) * Real.sin (k*t) * Real.sin h := by
  sorry

/-- Algebraic covariance of the invariant quadratic form for any real 2×2 matrix. -/
theorem invariantForm_covariant (a b c d : ℝ) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ).transpose *
        invariantForm a b c d * !![a,b;c,d] =
      (a*d-b*c) • invariantForm a b c d := by
  sorry

/-- Exact invariant-form identity; with determinant one the form is preserved. -/
theorem invariantForm_preserved (a b c d : ℝ) (hdet : a*d-b*c=1) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ).transpose *
        invariantForm a b c d * !![a,b;c,d] = invariantForm a b c d := by
  sorry

/-- The metric formula gives `sin θ I` on a rotation, before division. -/
theorem invariantForm_rotation (t : ℝ) :
    invariantForm (Real.cos t) (-Real.sin t) (Real.sin t) (Real.cos t) =
      Real.sin t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  sorry

/-- Rational algebra plus Pythagoras yields the continuum amplitude identity.
`h²=k²-l` corresponds to `h=κ`, `k²=E`, `l=λ` in the paper. -/
theorem continuum_amplitude_identity (k h l : ℝ) (hk : k ≠ 0) (hh : h ≠ 0)
    (henergy : h^2 = k^2-l) :
    (Real.cos h)^2 + (((k/h+h/k)/2)^2) * (Real.sin h)^2 =
      1 + l^2 * (Real.sin h)^2 / (4*k^2*h^2) := by
  sorry

/-- Exact conjugacy across any number of free discrete sites. -/
theorem discrete_free_power_conjugacy (k : ℝ) (n : ℕ) :
    discreteFree (2*Real.cos k)^n * discreteBasis k =
      discreteBasis k * rotation ((n:ℝ)*k) := by
  sorry

/-- Full discrete period normalisation, with `q=n+1` sites and the barrier last.
The nonsingular change of coordinates is written without an inverse so its
nonzero-sine hypothesis and multiplication order are visible. -/
theorem discrete_period_conjugacy (k l : ℝ) (n : ℕ) (hk : Real.sin k ≠ 0) :
    (discreteFree (2*Real.cos k-l) * discreteFree (2*Real.cos k)^n) * discreteBasis k =
      (discreteBasis k * shear (l/Real.sin k)) * rotation (((n:ℝ)+1)*k) := by
  sorry

/-- Every discrete period has determinant one, including a nonzero barrier. -/
theorem discrete_period_det (E l : ℝ) (n : ℕ) :
    (discreteFree (E-l) * discreteFree E^n).det = 1 := by
  sorry

/-- The lower bound on `cos² δ` used in the gap argument. -/
theorem cos_sq_lower (d : ℝ) : 1-d^2 ≤ (Real.cos d)^2 := by
  sorry

/-- An explicit choice of the small-gap constants: if `x=A λ²≤1` and
`δ²≤x/4`, the squared discriminant exceeds `1+x/2`. -/
theorem gap_margin (x d D : ℝ) (hx : 0 ≤ x) (hsmall : x ≤ 1)
    (hd : d^2 ≤ x/4) (hD : (1+x)*(1-d^2) ≤ D^2) :
    1+x/2 ≤ D^2 := by
  sorry

/-- The elementary comparison converting the metric bound to `1+O(η)`.
The range is explicit rather than an unspecified smallness assumption. -/
theorem sqrt_metric_ratio_bound (e : ℝ) (he : 0 ≤ e) (hsmall : e ≤ 1/2) :
    Real.sqrt ((1+e)/(1-e)) ≤ 1+2*e := by
  sorry

/-- A large relative transfer on an adjacent pair forces a large endpoint sum.
Here `a l` represents the Euclidean norm of a transfer at endpoint `l`.
This purely arithmetic statement does not assert spectral consequences. -/
theorem endpoint_sum_bound (m : ℕ) (a : ℕ → ℝ) (M : ℝ)
    (growth : ∃ s, s < m ∧ M ≤ a s * a (s + 1)) :
    2 * M ≤ ∑ l ∈ Finset.range (m + 1), (a l) ^ 2 := by
  sorry

/-- The integrated endpoint estimate, with the uniform moment bound explicit.
This is the measure-theoretic core of Proposition 2.3, conditional on a
spectral-measure input that must be independently established. -/
theorem integrated_endpoint_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (m : ℕ) (f : ℕ → α → ℝ) (M C : ℝ)
    (hint : ∀ l ∈ Finset.range (m + 1), Integrable (fun e => (f l e) ^ 2) μ)
    (moment : ∀ l ∈ Finset.range (m + 1), ∫ e, (f l e) ^ 2 ∂μ ≤ C)
    (growth : ∀ e, ∃ s, s < m ∧ M ≤ f s e * f (s + 1) e) :
    2 * M * μ.real Set.univ ≤ (m + 1 : ℝ) * C := by
  sorry

/-- The final limiting step of the endpoint argument. -/
theorem zero_of_endpoint_estimates (mass C : ℝ) (hmass : 0 ≤ mass)
    (m : ℕ → ℕ) (M : ℕ → ℝ)
    (estimate : ∀ j, 2 * M j * mass ≤ ((m j : ℝ) + 1) * C)
    (growth : Tendsto (fun j => M j / ((m j : ℝ) + 1)) atTop atTop) :
    mass = 0 := by
  sorry

/-- A finite measure with uniformly bounded squared endpoint moments vanishes
when, at each energy and stage, one adjacent endpoint product is at least
`M j`, and `M j / (m j + 1)` tends to infinity. This is the complete abstract
measure argument used in Proposition 2.3. It does not construct a spectral
measure, identify an absolutely continuous support, or prove the transfer
matrix inverse-norm identity needed to apply its product hypothesis. -/
theorem measure_zero_of_endpoint_growth {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (m : ℕ → ℕ)
    (f : ℕ → ℕ → α → ℝ) (M : ℕ → ℝ) (C : ℝ)
    (hint : ∀ j l, l ∈ Finset.range (m j + 1) →
      Integrable (fun e => (f j l e) ^ 2) μ)
    (moment : ∀ j l, l ∈ Finset.range (m j + 1) →
      ∫ e, (f j l e) ^ 2 ∂μ ≤ C)
    (relative_growth : ∀ j e, ∃ s, s < m j ∧
      M j ≤ f j s e * f j (s + 1) e)
    (growth : Tendsto (fun j => M j / ((m j : ℝ) + 1)) atTop atTop) :
    μ = 0 := by
  sorry

end Verified
end ACInstability

@[expose] public noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap ENNReal NNReal BigOperators

namespace ACInstability.Palomar

/-- The source cap height `h_(J+3)=(J+3)/2^((J+3)²)`, with natural
`J` shifted by three. Its value is explicit and independent of proof imports. -/
def capHeight (J : ℕ) : ℝ :=
  ((J+3:ℕ):ℝ) / (((2:ℕ)^((J+3)*(J+3)):ℕ):ℝ)

/-- The actual start `X_(J+3)` of block `J+3`, as the exact sum of
the preceding block lengths `m_j² q_j`. -/
def capStart (J : ℕ) : ℕ :=
  ∑ t ∈ Finset.range J, ((4:ℕ)^(t+3))^2*(2:ℕ)^((t+3)*(t+3))

/-- A named proof for the literal square-integrability exponent. -/
theorem lpExponentAtLeastTwo : Nat.AtLeastTwo 2 := ⟨by decide⟩

/-- The literal exponent2, with a named proof in its numeral instance so
the independently elaborated interfaces have identical definitions. -/
abbrev lpExponent : ℝ≥0∞ := @OfNat.ofNat ℝ≥0∞ 2
  (@instOfNatAtLeastTwo ℝ≥0∞ 2
    (@AddMonoidWithOne.toNatCast ℝ≥0∞
      (@AddCommMonoidWithOne.toAddMonoidWithOne ℝ≥0∞ ENNReal.instAddCommMonoidWithOne))
    lpExponentAtLeastTwo)

/-- Complex square-summable sequences; coordinate `n` is paper site `n+1`. -/
abbrev LatticeSpace := lp (fun _ : ℕ => ℂ) lpExponent

/-- Lebesgue measure on the actual open positive half-line. -/
def halfMeasure : Measure ℝ := volume.restrict (Ioi (0:ℝ))

/-- The actual complex Hilbert space `L²((0,∞))`, with a.e. equivalence. -/
abbrev HalfLineSpace := Lp ℂ lpExponent halfMeasure

/-- Compact smooth complex test functions supported strictly inside `(0,∞)`. -/
abbrev HalfLineTest := TestFunction (⟨Ioi (0:ℝ),isOpen_Ioi⟩ : Opens ℝ) ℂ ⊤

/-- Distributional first derivative. The conjugate-linear first inner-product
slot gives an equivalent standard complex test-function formulation. -/
def WeakDerivative (u g : HalfLineSpace) : Prop :=
  ∀ φ : HalfLineTest,
    (∫ x, inner ℂ (u x) (deriv φ x) ∂halfMeasure)=
      -(∫ x, inner ℂ (g x) (φ x) ∂halfMeasure)

/-- The ordinary H¹ trace at zero, represented explicitly by integration
against `exp(-x)`: integration by parts gives `u(0)=∫exp(-x)(u-u')`.
It is used only when `g` is the actual L² weak derivative of `u`. -/
def traceOf (u g : HalfLineSpace) : ℂ :=
  ∫ x, (Real.exp (-x):ℂ)*(u x-g x) ∂halfMeasure

/-- A fixed real discrete endpoint condition. `some b` means virtual value
`u₀=b u₁`; `none` means `u₁=0` and reindexes the surviving sites from site2. -/
def latticeBoundaryPotential (v : ℕ → ℝ) (β : Option ℝ) (n : ℕ) : ℝ :=
  match β with
  | some b => v n+if n=0 then b else 0
  | none => v (n+1)

/-- The exact Jacobi graph, with unit off-diagonals and its endpoint convention. -/
def jacobiGraph (v : ℕ → ℝ) (β : Option ℝ) (u f : LatticeSpace) : Prop :=
  f 0=u 1+(latticeBoundaryPotential v β 0:ℂ)*u 0 ∧
  ∀ n : ℕ, f (n+1)=u n+u (n+2)+(latticeBoundaryPotential v β (n+1):ℂ)*u (n+1)

/-- The exact differential graph on H²: `g=u'`, `h=u''` are L² weak
derivatives and `f=-h+Vu` a.e. `none` is Dirichlet; `some b` is
`u'(0)=b u(0)`. Infinity has no supplied boundary condition. -/
def schrodingerGraph (V : ℝ → ℝ) (β : Option ℝ) (u f : HalfLineSpace) : Prop :=
  ∃ g h : HalfLineSpace, WeakDerivative u g ∧ WeakDerivative g h ∧
    (match β with
     | none => traceOf u g=0
     | some b => traceOf g h=(b:ℂ)*traceOf u g) ∧
    (fun x => f x) =ᵐ[halfMeasure] (fun x => -h x+(V x:ℂ)*u x)

section Spectral
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An ordinary real projection-valued measure. The scalar diagonal fields
are genuine countably additive finite measures; their weld determines the
projections, which are normalized and multiplicative under intersection. -/
structure SpectralPVM where
  proj : ∀ B : Set ℝ, MeasurableSet B → (H →L[ℂ] H)
  diag : H → Measure ℝ
  diag_finite : ∀ u : H, IsFiniteMeasure (diag u)
  inner_proj : ∀ (B : Set ℝ) (hB : MeasurableSet B) (u : H),
    inner ℂ u (proj B hB u)=(((diag u B).toReal:ℝ):ℂ)
  proj_univ : proj univ MeasurableSet.univ=ContinuousLinearMap.id ℂ H
  proj_inter : ∀ (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C),
    proj B hB*proj C hC=proj (B∩C) (hB.inter hC)

variable {H}

/-- The graph is exactly that of this densely defined self-adjoint operator. -/
def IsSelfAdjointGraph (G : H → H → Prop) : Prop :=
  ∃ A : H →ₗ.[ℂ] H, Dense (A.domain:Set H) ∧ IsSelfAdjoint A ∧
    ∀ u f : H, G u f ↔ ∃ hu : u ∈ A.domain, A ⟨u,hu⟩=f

/-- Genuine spectral resolution of the specified graph: for every nonreal
`z`, a bounded two-sided inverse of `A-z` has precisely the scalar Cauchy
integrals of this PVM. This condition refers to every Hilbert-space vector. -/
def IsSpectralResolution (G : H → H → Prop) (P : SpectralPVM H) : Prop :=
  ∀ z : ℂ, z.im ≠ 0 → ∃ R : H →L[ℂ] H,
    (∀ u : H, G (R u) (u+z • R u)) ∧
    (∀ u f : H, G u f → R (f-z • u)=u) ∧
    (∀ u : H, Integrable (fun E : ℝ => ((E:ℂ)-z)⁻¹) (P.diag u)) ∧
    (∀ u : H, (∫ E : ℝ, ((E:ℂ)-z)⁻¹ ∂P.diag u)=inner ℂ u (R u))

/-- A finite scalar measure of maximal spectral type has exactly the null
Borel sets of the actual spectral projections. -/
def IsMaximalScalarMeasure (P : SpectralPVM H) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ (B : Set ℝ) (hB : MeasurableSet B),
    μ B=0 ↔ P.proj B hB=0

/-- Ordinary AC support modulo Lebesgue null sets, certified by an actual
self-adjoint graph, its resolvent-characterized PVM and a finite maximal
scalar measure. `S=∅` asserts vanishing AC spectrum, not empty spectrum. -/
def HasACSupport (G : H → H → Prop) (S : Set ℝ) : Prop :=
  IsSelfAdjointGraph G ∧ ∃ P : SpectralPVM H, IsSpectralResolution G P ∧
    ∃ μ : Measure ℝ, IsMaximalScalarMeasure P μ ∧
      ∀ᵐ E : ℝ ∂volume, 0 < μ.rnDeriv volume E ↔ E ∈ S

end Spectral

/-- Boundedness and pointwise decay for a lattice potential. -/
def BoundedDecayNat (v : ℕ → ℝ) : Prop :=
  (∃ B : ℝ, ∀ n : ℕ, |v n| ≤ B) ∧ Tendsto v atTop (nhds 0)

/-- Measurability, boundedness on `[0,∞)` and pointwise tail decay. -/
def BoundedDecayHalfLine (V : ℝ → ℝ) : Prop :=
  Measurable V ∧ (∃ B : ℝ, ∀ x : ℝ, 0 ≤ x → |V x| ≤ B) ∧
    Tendsto V atTop (nhds 0)

/-- Exact Dirichlet quadratic form on H¹₀, whose domain is `WeakDerivative
u g` and `traceOf u g=0`. -/
def dirichletForm (V : ℝ → ℝ) (u g : HalfLineSpace) : ℝ :=
  (∫ x, ‖g x‖^2 ∂halfMeasure)+(∫ x, V x*‖u x‖^2 ∂halfMeasure)

/-- The displayed form represents the actual Dirichlet graph on its domain. -/
def RepresentsDirichletForm (V : ℝ → ℝ) : Prop :=
  ∀ u du v dv f : HalfLineSpace, WeakDerivative u du → traceOf u du=0 →
    WeakDerivative v dv → schrodingerGraph V none v f →
    inner ℂ u f=inner ℂ du dv+
      ∫ x, (V x:ℂ)*inner ℂ (u x) (v x) ∂halfMeasure

/-- Both actual Dirichlet forms dominate the free form, with `ε=1,c=0`. -/
def FormComparison (V W : ℝ → ℝ) : Prop :=
  RepresentsDirichletForm V ∧ RepresentsDirichletForm (fun x => V x+W x) ∧
  ∀ u g : HalfLineSpace, WeakDerivative u g → traceOf u g=0 →
    Integrable (fun x => V x*‖u x‖^2) halfMeasure ∧
    Integrable (fun x => (V x+W x)*‖u x‖^2) halfMeasure ∧
    (∫ x, ‖g x‖^2 ∂halfMeasure) ≤ dirichletForm V u g ∧
    (∫ x, ‖g x‖^2 ∂halfMeasure) ≤ dirichletForm (fun x => V x+W x) u g

/-- The same capped perturbation for all exponents; natural `J` means the
paper's index `J+3`. -/
def capNat (w : ℕ → ℝ) (J n : ℕ) : ℝ := min (w n) (capHeight J)

/-- Literal half-line cap for Remark4.1, with the background left fixed. -/
def capHalfLine (W : ℝ → ℝ) (J : ℕ) (x : ℝ) : ℝ := min (W x) (capHeight J)

/-- Analytic properties of one common lattice/continuum witness. All real
exponents `p>1` quantify after these four potentials have been chosen. -/
def AnalyticWitness (v w : ℕ → ℝ) (V W : ℝ → ℝ) : Prop :=
  BoundedDecayNat v ∧ BoundedDecayNat w ∧
  BoundedDecayHalfLine V ∧ BoundedDecayHalfLine W ∧
  (∀ n : ℕ, 0 ≤ v n ∧ 0 ≤ w n) ∧
  (∀ x : ℝ, 0 ≤ x → 0 ≤ V x ∧ 0 ≤ W x) ∧
  Antitone w ∧ AntitoneOn W (Ici (0:ℝ)) ∧
  (∀ p : ℝ, 1 < p → Summable (fun n => w n^p) ∧
    MemLp W (ENNReal.ofReal p) halfMeasure) ∧
  (¬ Summable w) ∧ (∫⁻ x, ENNReal.ofReal (W x) ∂halfMeasure)=∞ ∧
  (∀ n : ℕ, ∀ x ∈ Ico (n:ℝ) (n+1), V x=v n ∧ W x=w n) ∧
  w 0=capHeight 0 ∧
  eVariationOn w univ=ENNReal.ofReal (capHeight 0) ∧
  eVariationOn W (Ici (0:ℝ))=ENNReal.ofReal (capHeight 0) ∧
  (¬ Summable (fun n => v n^2)) ∧
  (¬ IntegrableOn (fun x => V x^2) (Ioi (0:ℝ)))

/-- Every fixed left boundary has the specified full AC support; boundary
parameters quantify before their a.e. energy statements inside certificates. -/
def SpectralWitness (v w : ℕ → ℝ) (V W : ℝ → ℝ) : Prop :=
  (∀ β : Option ℝ,
    HasACSupport (jacobiGraph v β) (Ioo (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)) ∧
    HasACSupport (jacobiGraph (fun n => v n+w n) β) ∅ ∧
    ∀ J : ℕ, HasACSupport (jacobiGraph (fun n => v n+capNat w J n) β) ∅) ∧
  (∀ β : Option ℝ,
    HasACSupport (schrodingerGraph V β) (Ioi (0:ℝ)) ∧
    HasACSupport (schrodingerGraph (fun x => V x+W x) β) ∅ ∧
    ∀ J : ℕ, HasACSupport (schrodingerGraph (fun x => V x+capHalfLine W J x) β) ∅)

/-- Fixed-background caps, all their qualitative properties, exact supremum
and variation values, and convergence for every fixed real exponent `p>1`. -/
def CappedWitness (w : ℕ → ℝ) (W : ℝ → ℝ) : Prop :=
  (∀ J : ℕ,
    BoundedDecayNat (capNat w J) ∧ BoundedDecayHalfLine (capHalfLine W J) ∧
    (∀ n : ℕ, 0 ≤ capNat w J n) ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ capHalfLine W J x) ∧
    Antitone (capNat w J) ∧ AntitoneOn (capHalfLine W J) (Ici (0:ℝ)) ∧
    (∀ p : ℝ, 1 < p → Summable (fun n => capNat w J n^p) ∧
      MemLp (capHalfLine W J) (ENNReal.ofReal p) halfMeasure) ∧
    (¬ Summable (capNat w J)) ∧
    (∫⁻ x, ENNReal.ofReal (capHalfLine W J x) ∂halfMeasure)=∞ ∧
    IsGreatest (range (fun n : ℕ => ‖capNat w J n‖)) (capHeight J) ∧
    IsGreatest (range (fun x : ℝ≥0 => ‖capHalfLine W J x‖)) (capHeight J) ∧
    eVariationOn (capNat w J) univ=ENNReal.ofReal (capHeight J) ∧
    eVariationOn (capHalfLine W J) (Ici (0:ℝ))=ENNReal.ofReal (capHeight J) ∧
    (∀ n : ℕ, capStart J ≤ n → capNat w J n=w n) ∧
    (∀ x : ℝ, (capStart J:ℝ) ≤ x → capHalfLine W J x=W x)) ∧
  Tendsto (fun J : ℕ => capHeight J) atTop (nhds 0) ∧
  ∀ p : ℝ, 1 < p →
    Tendsto (fun J : ℕ => lpNorm (capNat w J) (ENNReal.ofReal p) Measure.count)
      atTop (nhds 0) ∧
    Tendsto (fun J : ℕ => lpNorm (capHalfLine W J) (ENNReal.ofReal p) halfMeasure)
      atTop (nhds 0)

section Essential
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {H}

/-- A standard normalized weak-null Weyl sequence for this exact graph.
The residual uses the actual graph values, with complex energy scalar. -/
def HasSingularSequence (G : H → H → Prop) (E : ℝ) : Prop :=
  ∃ u f : ℕ → H,
    (∀ n : ℕ, G (u n) (f n)) ∧
    Tendsto (fun n => ‖u n‖) atTop (nhds 1) ∧
    (∀ g : H, Tendsto (fun n => inner ℂ g (u n)) atTop (nhds 0)) ∧
    Tendsto (fun n => ‖f n-(E:ℂ) • u n‖) atTop (nhds 0)

/-- The genuine singular-sequence essential spectrum of a densely defined
self-adjoint graph, with equality as sets of real energies. -/
def HasEssentialSpectrum (G : H → H → Prop) (S : Set ℝ) : Prop :=
  IsSelfAdjointGraph G ∧ ∀ E : ℝ, HasSingularSequence G E ↔ E ∈ S
/-- Failure of a bounded two-sided inverse for the actual graph at a real
energy. This is the ordinary spectral-point condition. -/
def IsRealSpectralPoint (G : H → H → Prop) (E : ℝ) : Prop :=
  ¬ ∃ R : H →L[ℂ] H,
    (∀ u : H, G (R u) (u+(E:ℂ) • R u)) ∧
    (∀ u f : H, G u f → R (f-(E:ℂ) • u)=u)

/-- An actual nonzero eigenvector of the specified graph. -/
def HasNonzeroEigenvector (G : H → H → Prop) (E : ℝ) : Prop :=
  ∃ u : H, u ≠ 0 ∧ G u ((E:ℂ) • u)

/-- For a linear self-adjoint graph this span is its actual eigenspace. -/
def eigenvectorSpan (G : H → H → Prop) (E : ℝ) : Submodule ℂ H :=
  Submodule.span ℂ {u : H | G u ((E:ℂ) • u)}

/-- Isolation among actual real spectral points. The graph is self-adjoint
in the witnesses, so its spectrum lies on the real axis. -/
def IsIsolatedRealSpectralPoint (G : H → H → Prop) (E : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ F : ℝ,
    |F-E| < r → IsRealSpectralPoint G F → F=E

/-- Every spectral point outside the essential set is an isolated eigenvalue
with nonzero finite-dimensional eigenspace. -/
def DiscreteSpectrumOutside (G : H → H → Prop) (S : Set ℝ) : Prop :=
  ∀ E : ℝ, E ∉ S → IsRealSpectralPoint G E →
    HasNonzeroEigenvector G E ∧
    FiniteDimensional ℂ (eigenvectorSpan G E) ∧ IsIsolatedRealSpectralPoint G E

end Essential

/-- The same witnesses have the free closed essential bands, including the
full perturbation and every cap, for all fixed left boundary conditions. -/
def EssentialWitness (v w : ℕ → ℝ) (V W : ℝ → ℝ) : Prop :=
  (∀ β : Option ℝ,
    HasEssentialSpectrum (jacobiGraph v β)
      (Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)) ∧
    HasEssentialSpectrum (jacobiGraph (fun n => v n+w n) β)
      (Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)) ∧
    ∀ J : ℕ, HasEssentialSpectrum (jacobiGraph (fun n => v n+capNat w J n) β)
      (Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ))) ∧
  (∀ β : Option ℝ,
    HasEssentialSpectrum (schrodingerGraph V β) (Ici (0:ℝ)) ∧
    HasEssentialSpectrum (schrodingerGraph (fun x => V x+W x) β) (Ici (0:ℝ)) ∧
    ∀ J : ℕ, HasEssentialSpectrum (schrodingerGraph (fun x => V x+capHalfLine W J x) β)
      (Ici (0:ℝ)))

/-- The actual discrete-spectrum interpretation outside the free essential
bands, for the same backgrounds, full perturbations, caps and fixed boundaries. -/
def DiscreteSpectrumWitness (v w : ℕ → ℝ) (V W : ℝ → ℝ) : Prop :=
  (∀ β : Option ℝ,
    DiscreteSpectrumOutside (jacobiGraph v β)
      (Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)) ∧
    DiscreteSpectrumOutside (jacobiGraph (fun n => v n+w n) β)
      (Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)) ∧
    ∀ J : ℕ, DiscreteSpectrumOutside (jacobiGraph (fun n => v n+capNat w J n) β)
      (Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ))) ∧
  (∀ β : Option ℝ,
    DiscreteSpectrumOutside (schrodingerGraph V β) (Ici (0:ℝ)) ∧
    DiscreteSpectrumOutside (schrodingerGraph (fun x => V x+W x) β) (Ici (0:ℝ)) ∧
    ∀ J : ℕ, DiscreteSpectrumOutside (schrodingerGraph (fun x => V x+capHalfLine W J x) β)
      (Ici (0:ℝ)))

/-- Real two-dimensional state-transfer matrices. -/
abbrev RealTransferMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- Energy first, then nonnegative spatial endpoint. -/
abbrev RealTransferFamily := ℝ → ℝ → RealTransferMatrix

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean induced operator norm, fixed explicitly for all criteria. -/
def euclideanMatrixNorm (M : RealTransferMatrix) : ℝ := ‖M‖

/-- A measurable real potential bounded on the actual open half-line. -/
def BoundedHalfLinePotential (V : ℝ → ℝ) : Prop :=
  Measurable V ∧ ∃ B : ℝ, ∀ x : ℝ, 0 < x → |V x| ≤ B

/-- The genuine normalized fundamental for `-u''+Vu=Eu`, in scalar
coordinate integral form. No classical derivative of measurable V is assumed. -/
def IsFundamentalTransfer (V : ℝ → ℝ) (T : RealTransferFamily) : Prop :=
  (∀ E : ℝ, T E 0=1 ∧ ContinuousOn (T E) (Ici (0:ℝ)) ∧
    (∀ x : ℝ, 0 ≤ x → (T E x).det=1) ∧
    ∀ x : ℝ, 0 ≤ x → ∀ j : Fin 2,
      T E x 0 j=(1:RealTransferMatrix) 0 j+(∫ s in (0:ℝ)..x, T E s 1 j) ∧
      T E x 1 j=(1:RealTransferMatrix) 1 j+
        (∫ s in (0:ℝ)..x, (V s-E)*T E s 0 j)) ∧
  ∀ x : ℝ, 0 ≤ x → Continuous (fun E : ℝ => T E x)

/-- Full recalled Lemma2.1: the spatial bound may depend on energy. -/
def BoundedTransferToAC (T : RealTransferFamily) (S : Set ℝ) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B →
    (∀ᵐ E : ℝ ∂volume, E ∈ B → ∃ C : ℝ,
      ∀ x : ℝ, 0 ≤ x → euclideanMatrixNorm (T E x) ≤ C) →
    volume (B\S)=0

/-- Full recalled Lemma2.2, with a literal real density and one common
finite measure/constant chosen before all spatial points. Empty intervals
are allowed. The support statement is modulo Lebesgue-null sets. -/
def CompactTransferMoments (T : RealTransferFamily) (S : Set ℝ) : Prop :=
  ∀ a b : ℝ, ∃ (ν : Measure ℝ) (h : ℝ → ℝ) (C : ℝ),
    IsFiniteMeasure ν ∧ Measurable h ∧ Integrable h volume ∧
    (∀ E : ℝ, 0 ≤ h E) ∧
    ν=volume.withDensity (fun E : ℝ => ENNReal.ofReal (h E)) ∧
    (∀ E : ℝ, E ∉ Icc a b → h E=0) ∧
    (∀ᵐ E : ℝ ∂volume, 0 < h E ↔ E ∈ Icc a b ∧ E ∈ S) ∧
    0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      Integrable (fun E : ℝ => euclideanMatrixNorm (T E x)^2) ν ∧
      (∫ E : ℝ, euclideanMatrixNorm (T E x)^2 ∂ν) ≤ C

/-- Full Proposition2.3: endpoint arrays are fixed before the energy,
while the successful adjacent index may depend on that energy. -/
def EndpointGrowthExclusion (T : RealTransferFamily) (S : Set ℝ) : Prop :=
  ∀ (a b : ℝ) (m : ℕ → ℕ) (M : ℕ → ℝ) (x : ℕ → ℕ → ℝ),
    (∀ j l : ℕ, l ≤ m j → 0 ≤ x j l) →
    (∀ j : ℕ, StrictMonoOn (x j) (Iic (m j))) →
    (∀ j : ℕ, 0 < M j) →
    (∀ j : ℕ, ∀ E ∈ Icc a b, ∃ s : ℕ, s < m j ∧
      M j ≤ euclideanMatrixNorm (T E (x j (s+1))*(T E (x j s))⁻¹)) →
    Tendsto (fun j : ℕ => M j/((m j:ℝ)+1)) atTop atTop →
    volume (Icc a b∩S)=0

/-- The actual fundamental and a common measurable AC-support representative
for every fixed boundary, with all three general continuum criteria. -/
def GeneralContinuumCriteria (V : ℝ → ℝ) : Prop :=
  ∃ (T : RealTransferFamily) (S : Set ℝ),
    IsFundamentalTransfer V T ∧ MeasurableSet S ∧
    (∀ β : Option ℝ, HasACSupport (schrodingerGraph V β) S) ∧
    BoundedTransferToAC T S ∧ CompactTransferMoments T S ∧ EndpointGrowthExclusion T S

/-- Discrete energy-to-endpoint transfer family; v(n) is paper site n+1. -/
abbrev DiscreteTransferFamily := ℝ → ℕ → RealTransferMatrix

/-- An arbitrary bounded real lattice potential, with no sign or decay condition. -/
def BoundedLatticePotential (v : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, |v n| ≤ B

/-- The actual ordered discrete fundamental, including normalization,
determinant one and continuity in the real energy. -/
def IsDiscreteFundamentalTransfer (v : ℕ → ℝ) (T : DiscreteTransferFamily) : Prop :=
  (∀ E : ℝ, T E 0=1 ∧
    (∀ n : ℕ, T E (n+1)=!![E-v n,-1;1,0]*T E n) ∧
    ∀ n : ℕ, (T E n).det=1) ∧
  ∀ n : ℕ, Continuous (fun E : ℝ => T E n)

/-- Full discrete Lemma2.1, with a bound depending on energy. -/
def BoundedDiscreteTransferToAC (T : DiscreteTransferFamily) (S : Set ℝ) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B →
    (∀ᵐ E : ℝ ∂volume, E ∈ B → ∃ C : ℝ,
      ∀ n : ℕ, euclideanMatrixNorm (T E n) ≤ C) →
    volume (B\S)=0

/-- Full discrete Lemma2.2: a literal real density and one common finite
measure/constant chosen before every natural spatial endpoint. -/
def CompactDiscreteTransferMoments (T : DiscreteTransferFamily) (S : Set ℝ) : Prop :=
  ∀ a b : ℝ, ∃ (ν : Measure ℝ) (h : ℝ → ℝ) (C : ℝ),
    IsFiniteMeasure ν ∧ Measurable h ∧ Integrable h volume ∧
    (∀ E : ℝ, 0 ≤ h E) ∧
    ν=volume.withDensity (fun E : ℝ => ENNReal.ofReal (h E)) ∧
    (∀ E : ℝ, E ∉ Icc a b → h E=0) ∧
    (∀ᵐ E : ℝ ∂volume, 0 < h E ↔ E ∈ Icc a b ∧ E ∈ S) ∧
    0 < C ∧ ∀ n : ℕ,
      Integrable (fun E : ℝ => euclideanMatrixNorm (T E n)^2) ν ∧
      (∫ E : ℝ, euclideanMatrixNorm (T E n)^2 ∂ν) ≤ C

/-- Full discrete Proposition2.3, retaining natural strictly ordered endpoints,
positive growth thresholds and an energy-dependent successful adjacent index. -/
def DiscreteEndpointGrowthExclusion (T : DiscreteTransferFamily) (S : Set ℝ) : Prop :=
  ∀ (a b : ℝ) (m : ℕ → ℕ) (M : ℕ → ℝ) (x : ℕ → ℕ → ℕ),
    (∀ j : ℕ, StrictMonoOn (x j) (Iic (m j))) →
    (∀ j : ℕ, 0 < M j) →
    (∀ j : ℕ, ∀ E ∈ Icc a b, ∃ s : ℕ, s < m j ∧
      M j ≤ euclideanMatrixNorm (T E (x j (s+1))*(T E (x j s))⁻¹)) →
    Tendsto (fun j : ℕ => M j/((m j:ℝ)+1)) atTop atTop →
    volume (Icc a b∩S)=0

/-- The general lattice fundamental and common actual AC-support representative
for every fixed boundary, with all three general discrete criteria. -/
def GeneralDiscreteCriteria (v : ℕ → ℝ) : Prop :=
  ∃ (T : DiscreteTransferFamily) (S : Set ℝ),
    IsDiscreteFundamentalTransfer v T ∧ MeasurableSet S ∧
    (∀ β : Option ℝ, HasACSupport (jacobiGraph v β) S) ∧
    BoundedDiscreteTransferToAC T S ∧ CompactDiscreteTransferMoments T S ∧
    DiscreteEndpointGrowthExclusion T S

end ACInstability.Palomar

namespace ACInstability.Verified

/-- Theorem1.1 and Remark4.1 together. One common construction supplies both
models and all fixed left boundary conditions. The same backgrounds are kept
for every cap; the perturbations are chosen before the universal exponent.
Every spectral assertion concerns the actual graph/resolvent/PVM data.
The analytic witness also records the paper's exact variation and failure of
square integrability of its background. See the adjacent explicit predicates.
This does not assert essential-spectrum equalities or the general recalled
Last–Simon theorems; those obligations are inventoried separately. -/
theorem paper_main_and_small_norm_refinement :
    ∃ (v w : ℕ → ℝ) (V W : ℝ → ℝ),
      Palomar.AnalyticWitness v w V W ∧
      Palomar.SpectralWitness v w V W ∧
      Palomar.FormComparison V W ∧
      Palomar.CappedWitness w W := by
  sorry

/-- The full counterexample and capped refinement, with their actual free
essential spectra. All conclusions use the same four witness potentials.
The essential spectra are genuine normalized weak-null Weyl-sequence sets
of the specified self-adjoint graphs. The all-boundary and capped essential
equalities strengthen the displayed Dirichlet essential-spectrum assertions.
Every actual real spectral point outside these closed bands is an isolated
eigenvalue of finite multiplicity, for the same graph operators.
No assertion of pure AC spectrum or of an empty perturbed spectrum is made. -/
theorem paper_main_refinement_and_essential_spectra :
    ∃ (v w : ℕ → ℝ) (V W : ℝ → ℝ),
      Palomar.AnalyticWitness v w V W ∧
      Palomar.SpectralWitness v w V W ∧
      Palomar.FormComparison V W ∧
      Palomar.CappedWitness w W ∧
      Palomar.EssentialWitness v w V W ∧
      Palomar.DiscreteSpectrumWitness v w V W := by
  sorry

/-- The full general-potential continuum conclusions of recalled Lemmas2.1
and2.2 and Proposition2.3. The potential is any bounded measurable real V;
there is no cell, sign, decay or assumed-moment hypothesis. T is the genuine
coordinate-integral fundamental and all transfer norms are Euclidean. This
does not assert the entire cited Last-Simon liminf characterization. -/
theorem general_continuum_spectral_criteria :
    ∀ V : ℝ → ℝ, Palomar.BoundedHalfLinePotential V →
      Palomar.GeneralContinuumCriteria V := by
  sorry

/-- The full general-potential discrete conclusions of recalled Lemmas2.1
and2.2 and Proposition2.3, for every bounded real sequence. The recurrence
uses zero-based v(n)=paper v(n+1); all transfer norms are Euclidean. There is
no sign, decay, periodicity or assumed spectral-moment hypothesis. -/
theorem general_discrete_spectral_criteria :
    ∀ v : ℕ → ℝ, Palomar.BoundedLatticePotential v →
      Palomar.GeneralDiscreteCriteria v := by
  sorry

end ACInstability.Verified

namespace ACInstability.Palomar
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace ENNReal NNReal BigOperators ContDiff

/-- Ordinary whole-line carriers, with no endpoint summand or boundary. -/
abbrev WholeLatticeSpace := lp (fun _ : ℤ => ℂ) lpExponent
abbrev WholeLineSpace := Lp ℂ lpExponent (volume : Measure ℝ)
abbrev WholeLineTest := TestFunction (⟨univ,isOpen_univ⟩ : Opens ℝ) ℂ ⊤
def WholeWeakDerivative (u g : WholeLineSpace) : Prop :=
  ∀ φ : WholeLineTest, (∫ x, inner ℂ (u x) (deriv φ x)) = -(∫ x, inner ℂ (g x) (φ x))
def wholeJacobiGraph (v : ℤ → ℝ) (u f : WholeLatticeSpace) : Prop :=
  ∀ n : ℤ, f n=u (n-1)+u (n+1)+(v n:ℂ)*u n
def wholeSchrodingerGraph (V : ℝ → ℝ) (u f : WholeLineSpace) : Prop :=
  ∃ g h : WholeLineSpace, WholeWeakDerivative u g ∧ WholeWeakDerivative g h ∧
    (fun x => f x) =ᵐ[volume] (fun x => -h x+(V x:ℂ)*u x)
/-- q-1 zero sites/units followed by one barrier, extended through all periods. -/
def periodicWholeSite (l : ℝ) (q : ℕ) (n : ℤ) : ℝ := if n%(q:ℤ)=(q:ℤ)-1 then l else 0
def periodicWholePotential (l : ℝ) (q : ℕ) (x : ℝ) : ℝ := periodicWholeSite l q ⌊x⌋
def discreteMonodromy (l : ℝ) (q : ℕ) (E : ℝ) : RealTransferMatrix :=
  !![E-l,-1;1,0]*!![E,-1;1,0]^(q-1)
open scoped Matrix.Norms.Operator in
def continuumOscillator (v E t : ℝ) : RealTransferMatrix :=
  NormedSpace.exp (t • (!![0,1;v-E,0] : RealTransferMatrix))
def continuumMonodromy (l : ℝ) (q : ℕ) (E : ℝ) : RealTransferMatrix :=
  continuumOscillator l E 1*continuumOscillator 0 E ((q:ℝ)-1)
def halfTrace (M : RealTransferMatrix) : ℝ := Matrix.trace M/((2:ℕ):ℝ)
/-- Genuine bounded-inverse spectrum and its gap connected components. -/
def FloquetSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (G : H → H → Prop) (D : ℝ → ℝ) : Prop :=
  IsSelfAdjointGraph G ∧ (∀ E : ℝ, IsRealSpectralPoint G E ↔ |D E|≤1) ∧
  ∀ E : ℝ, connectedComponentIn {t | ¬IsRealSpectralPoint G t} E =
    connectedComponentIn {t | 1 < |D t|} E

/-- Literal normalized partial-barrier factor and source complex amplitude. -/
def continuumBracket (p : (ℝ×ℝ)×ℝ) : RealTransferMatrix :=
  let S : RealTransferMatrix := !![1,0;0,-Real.sqrt p.1.1]
  S⁻¹*continuumOscillator p.1.2 p.1.1 p.2*continuumOscillator 0 p.1.1 (-p.2)*S
def continuumZ (p : ℝ×ℝ) : ℂ :=
  Complex.exp (-(Real.sqrt p.1:ℂ)*Complex.I)*((Real.cos (Real.sqrt (p.1-p.2)):ℂ)+
    Complex.I*((((Real.sqrt p.1/Real.sqrt (p.1-p.2)+Real.sqrt (p.1-p.2)/Real.sqrt p.1)/
      ((2:ℕ):ℝ))*Real.sin (Real.sqrt (p.1-p.2)):ℝ):ℂ))
def discretePhaseCorrection (p : ℝ×ℝ) : ℝ :=
  Real.arctan (p.2/(((2:ℕ):ℝ)*Real.sin (Real.arccos (p.1/((2:ℕ):ℝ)))))
open scoped Matrix.Norms.L2Operator in
def PhaseSourceFacts : Prop :=
  ContDiffOn ℝ ∞ discretePhaseCorrection {p | p.1∈Ioo (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)} ∧
  ContDiffOn ℝ ∞ continuumBracket {p | 0<p.1.1 ∧ p.1.2<p.1.1} ∧
  ContDiffOn ℝ ∞ continuumZ {p | 0<p.1 ∧ p.2<p.1} ∧
  (∀ E : ℝ, 0<E → continuumZ (E,0)=1 ∧ ∀ t : ℝ, continuumBracket ((E,0),t)=1) ∧
  (∀ E l : ℝ, 0<E → l<E → 0<‖continuumZ (E,l)‖ ∧
    ‖continuumZ (E,l)‖^2=1+l^2*Real.sin (Real.sqrt (E-l))^2/(((4:ℕ):ℝ)*E*(E-l)) ∧
    ∀ q : ℕ, 2≤q → halfTrace (continuumMonodromy l q E)=
      (Complex.exp (((q:ℝ)*Real.sqrt E:ℂ)*Complex.I)*continuumZ (E,l)).re ∧
      halfTrace (continuumMonodromy l q E)=‖continuumZ (E,l)‖*
        Real.cos ((q:ℝ)*Real.sqrt E+Complex.arg (continuumZ (E,l)))) ∧
  (∀ a b : ℝ, 0<a → ∀ e : ℝ, 0<e → ∃ d : ℝ, 0<d ∧
    ∀ l : ℝ, |l|<d → ∀ E∈Icc a b, ‖continuumZ (E,l)-1‖<e) ∧
  (∀ a b : ℝ, 0<a → ∃ d : ℝ, 0<d ∧ ∀ E∈Icc a b, ∀ l : ℝ, |l|<d →
    0<(continuumZ (E,l)).re ∧
    Complex.arg (continuumZ (E,l))=Real.arctan ((continuumZ (E,l)).im/(continuumZ (E,l)).re) ∧
    ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => Complex.arg (continuumZ p)) (E,l))

/-- Full-period bad-set length, actual period cover and its arbitrary-interval count. -/
def ExactArcsineSourceFacts : Prop := ∀ q : ℕ, 0<q →
  (∀ m : ℤ, ∀ a : ℝ, 0≤a → a≤1 →
    volume (Ico ((m:ℝ)*Real.pi/(q:ℝ)) (((m:ℝ)+1)*Real.pi/(q:ℝ))∩
      {k : ℝ | |Real.sin ((q:ℝ)*k)|<a})=ENNReal.ofReal (((2:ℕ):ℝ)*Real.arcsin a/(q:ℝ))) ∧
  (∀ a b : ℝ, a≤b →
    ((Finset.Icc ⌊(q:ℝ)*a/Real.pi⌋ ⌊(q:ℝ)*b/Real.pi⌋).card:ℝ)≤(q:ℝ)*(b-a)/Real.pi+((2:ℕ):ℝ) ∧
    ∀ x∈Icc a b, ∃ m∈Finset.Icc ⌊(q:ℝ)*a/Real.pi⌋ ⌊(q:ℝ)*b/Real.pi⌋,
      x∈Ico ((m:ℝ)*Real.pi/(q:ℝ)) (((m:ℝ)+1)*Real.pi/(q:ℝ)))
def hyperbolicTraceSign (M : RealTransferMatrix) : ℝ := if 0≤halfTrace M then 1 else -1
def HyperbolicSourceFacts : Prop := ∀ M : RealTransferMatrix, M.det=1 → 1 < |halfTrace M| →
  ∃ g : ℝ, 0<g ∧ Real.cosh g=|halfTrace M| ∧ Real.sinh g^2=(halfTrace M)^2-1 ∧
    spectrum ℂ (M.map Complex.ofReal)=
      {((hyperbolicTraceSign M:ℝ):ℂ)*(Real.exp g:ℂ),
       ((hyperbolicTraceSign M:ℝ):ℂ)*(Real.exp (-g):ℂ)} ∧
    ∀ r : ℕ, Real.exp (g*(r:ℝ))≤euclideanMatrixNorm (M^r)
/-- Literal convergence and spatial means, supplementary to the spectral lemmas. -/
def ElementarySourceFacts : Prop :=
  (∀ C : ℝ, 0≤C → Multipliable (fun j : ℕ => 1+C*Real.sqrt (1/((2:ℕ):ℝ)^(j+3)))) ∧
  (∀ f : ℕ → ℝ, ∀ C : ℝ, 0≤C → (∀ n, |f n|≤C) → ∀ N : ℕ, 0<N →
    (∑ n∈Finset.range N, (f (n+1))^2)/(N:ℝ)≤C^2) ∧
  (∀ f : ℝ → ℝ, ∀ C : ℝ, 0≤C → ContinuousOn f (Ici 0) → (∀ x≥0, |f x|≤C) →
    ∀ L : ℝ, 0<L → (∫ x in 0..L, (f x)^2)/L≤C^2)
end ACInstability.Palomar

namespace ACInstability.Verified
/-- Actual whole-line spectra at every real energy, and actual spectral gap components. -/
theorem periodic_discrete_floquet : ∀ (l : ℝ) (q : ℕ), 0<l → 2≤q →
  Palomar.FloquetSpectrum (Palomar.wholeJacobiGraph (Palomar.periodicWholeSite l q))
    (fun E => Palomar.halfTrace (Palomar.discreteMonodromy l q E)) := by sorry
theorem periodic_continuum_floquet : ∀ (l : ℝ) (q : ℕ), 0<l → 2≤q →
  Palomar.FloquetSpectrum (Palomar.wholeSchrodingerGraph (Palomar.periodicWholePotential l q))
    (fun E => Palomar.halfTrace (Palomar.continuumMonodromy l q E)) := by sorry
/-- Literal source formulas and regularity, beyond their previously proved consequences. -/
theorem periodic_cell_complex_phase_regularities : Palomar.PhaseSourceFacts := by sorry
theorem arcsine_full_period_and_counting : Palomar.ExactArcsineSourceFacts := by sorry
theorem sl2_hyperbolic_spectral_formula : Palomar.HyperbolicSourceFacts := by sorry
theorem source_product_and_spatial_means : Palomar.ElementarySourceFacts := by sorry
end ACInstability.Verified

namespace ACInstability.Palomar
/-- The preceding Floquet theorems identify this set with the actual operator gaps. -/
def periodicGapSet (P : ℝ → RealTransferMatrix) : Set ℝ := {x | 1 < |halfTrace (P x)|}
def GapComponentGeometry (P : ℝ → RealTransferMatrix) (phi : ℝ → ℝ)
    (innerWidth outerWidth growth : ℝ) (box : Set ℝ) (x : ℝ) : Prop :=
  ∃ z∈box, ∃ m : ℤ, phi z=(m:ℝ)*Real.pi ∧
    z∈connectedComponentIn (periodicGapSet P) x ∧
    Icc (z-innerWidth) (z+innerWidth)⊆connectedComponentIn (periodicGapSet P) x ∧
    connectedComponentIn (periodicGapSet P) x⊆Icc (z-outerWidth) (z+outerWidth) ∧
    (∀ y∈Icc (z-innerWidth) (z+innerWidth), ∃ mu : ℂ,
      mu∈spectrum ℂ ((P y).map Complex.ofReal) ∧ Real.exp growth≤‖mu‖) ∧
    (∀ y∈connectedComponentIn (periodicGapSet P) x, ∀ n : ℤ,
      phi y=(n:ℝ)*Real.pi → y=z ∧ n=m)
def UniformGapGeometry (P : ℝ → ℕ → ℝ → RealTransferMatrix)
    (phi : ℝ → ℕ → ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ a b : ℝ, a≤b → Icc a b⊆D →
    ∃ A B delta : ℝ, A<a ∧ b<B ∧ Icc A B⊆D ∧ 0<delta ∧
    ∃ Q : ℕ, 2≤Q ∧ ∃ u v g d e : ℝ, 0<u ∧ 0<v ∧ 0<g ∧ 0<d ∧ 0<e ∧
      ∀ l∈Ioo (0:ℝ) delta, ∀ q : ℕ, Q≤q →
        (∀ x∈Icc a b, x∈periodicGapSet (P l q) →
          GapComponentGeometry (P l q) (phi l q) (u*l/(q:ℝ)) (v*l/(q:ℝ)) (g*l) (Icc A B) x) ∧
        (∀ z∈Icc A B, ∀ w∈Icc A B, ∀ m : ℤ,
          phi l q z=(m:ℝ)*Real.pi → phi l q w=((m:ℝ)+1)*Real.pi →
            d/(q:ℝ)≤w-z ∧ w-z≤e/(q:ℝ))
def discreteGeometryPhase (l : ℝ) (q : ℕ) (E : ℝ) : ℝ :=
  -((q:ℝ)*Real.arccos (E/((2:ℕ):ℝ))+discretePhaseCorrection (E,l))
def continuumGeometryPhase (l : ℝ) (q : ℕ) (E : ℝ) : ℝ :=
  (q:ℝ)*Real.sqrt E+Real.arctan ((continuumZ (E,l)).im/(continuumZ (E,l)).re)
end ACInstability.Palomar

namespace ACInstability.Verified
/-- Every gap in a regular box, its inner growth portion, full outer width, and adjacent-center spacing. -/
theorem uniform_periodic_gap_geometry :
  Palomar.UniformGapGeometry Palomar.discreteMonodromy Palomar.discreteGeometryPhase
    (Ioo (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)) ∧
  Palomar.UniformGapGeometry Palomar.continuumMonodromy Palomar.continuumGeometryPhase
    {E : ℝ | 0<E ∧ Real.sin (Real.sqrt E)≠0} := by sorry
end ACInstability.Verified