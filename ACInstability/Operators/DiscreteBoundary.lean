module
public import ACInstability.Spectral.ACBoundary
public import Mathlib.Tactic.LinearCombination

/-! Fixed real separated boundary conditions for the half-line Jacobi
recurrence. Source site 1 is coordinate 0. `robin c` means the virtual site
value u₀=c u₁, so c=0 is the paper's Dirichlet operator. `firstSiteZero`
means u₁=0; the surviving Hilbert space starts at source site 2, identified
with the same zero-based ℓ² space by reindexing. These two forms cover every
nontrivial real homogeneous relation between u₀ and u₁. -/

public noncomputable section
open MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace
namespace ACInstability.Discrete
open ACInstability.Spectral

inductive LeftBoundary where
  | robin (c : ℝ)
  | firstSiteZero

@[expose] def LeftBoundary.Holds (β : LeftBoundary) (ghost first : ℂ) : Prop :=
  match β with
  | .robin c => ghost=(c : ℂ)*first
  | .firstSiteZero => first=0

/-- Every nonzero real homogeneous separated boundary relation has one of the
represented forms, including the endpoint where the first site vanishes. -/
theorem LeftBoundary.covers_real_relation (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ β : LeftBoundary, ∀ ghost first : ℂ,
      ((a : ℂ)*ghost+(b : ℂ)*first=0 ↔ β.Holds ghost first) := by
  by_cases ha : a=0
  · refine ⟨.firstSiteZero, ?_⟩
    intro ghost first
    have hb : (b : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      exact hab.resolve_left (fun h => h ha)
    simp only [ha, Complex.ofReal_zero, zero_mul, zero_add, LeftBoundary.Holds,
      mul_eq_zero, hb, false_or]
  · refine ⟨.robin (-b/a), ?_⟩
    intro ghost first
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have hcoeffR : a*(-b/a) = -b := by field_simp
    have hcoeff : (a : ℂ)*((-b/a : ℝ) : ℂ)=-(b : ℂ) := by exact_mod_cast hcoeffR
    change ((a : ℂ)*ghost+(b : ℂ)*first=0 ↔ ghost=((-b/a : ℝ) : ℂ)*first)
    constructor
    · intro h
      apply mul_left_cancel₀ haC
      rw [← mul_assoc, hcoeff]
      linear_combination h
    · intro h
      rw [h, ← mul_assoc, hcoeff]
      ring

@[expose] def firstSiteChange (c : ℝ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (Pi.single 0 c) |c|
    (fun n => by
      by_cases hn : n=0
      · subst n; simp [Pi.single_apply, Real.norm_eq_abs]
      · simp [Pi.single_apply, hn, abs_nonneg])

@[simp] theorem firstSiteChange_zero (c : ℝ) : firstSiteChange c 0=c := by
  simp [firstSiteChange, Pi.single_apply]

@[simp] theorem firstSiteChange_succ (c : ℝ) (n : ℕ) : firstSiteChange c (n+1)=0 := by
  simp [firstSiteChange, Pi.single_apply]

/-- The boundary relation u₀=c u₁ adds c to the first diagonal coefficient. -/
@[expose] def robinPotential (v : ℕ →ᵇ ℝ) (c : ℝ) : ℕ →ᵇ ℝ := v+firstSiteChange c

@[simp] theorem robinPotential_zero (v : ℕ →ᵇ ℝ) (c : ℝ) : robinPotential v c 0=v 0+c := by
  simp [robinPotential]

@[simp] theorem robinPotential_succ (v : ℕ →ᵇ ℝ) (c : ℝ) (n : ℕ) :
    robinPotential v c (n+1)=v (n+1) := by simp [robinPotential]

theorem tailPotential_robinPotential (v : ℕ →ᵇ ℝ) (c : ℝ) :
    tailPotential (robinPotential v c)=tailPotential v := by
  ext n
  simp

@[expose] def boundaryPotential (v : ℕ →ᵇ ℝ) : LeftBoundary → ℕ →ᵇ ℝ
  | .robin c => robinPotential v c
  | .firstSiteZero => tailPotential v

/-- The genuine bounded self-adjoint Jacobi operator for a fixed boundary. -/
@[expose] def boundaryJacobi (v : ℕ →ᵇ ℝ) (β : LeftBoundary) : State →L[ℂ] State :=
  jacobi (boundaryPotential v β)

theorem boundaryJacobi_selfAdjoint (v : ℕ →ᵇ ℝ) (β : LeftBoundary) :
    IsSelfAdjoint (boundaryJacobi v β) := jacobi_selfAdjoint _

theorem boundaryJacobi_robin_zero_coordinate (v : ℕ →ᵇ ℝ) (c : ℝ) (u : State) :
    boundaryJacobi v (.robin c) u 0 =
      (c : ℂ)*u 0+u 1+(v 0 : ℂ)*u 0 := by
  change jacobi (robinPotential v c) u 0= _
  rw [jacobi_zero_coordinate, robinPotential_zero, Complex.ofReal_add]
  ring

theorem boundaryJacobi_robin_succ_coordinate (v : ℕ →ᵇ ℝ) (c : ℝ) (u : State) (n : ℕ) :
    boundaryJacobi v (.robin c) u (n+1) =u n+u (n+2)+(v (n+1) : ℂ)*u (n+1) := by
  change jacobi (robinPotential v c) u (n+1)= _
  rw [jacobi_succ_coordinate, robinPotential_succ]

@[expose] def boundaryMeasure (v : ℕ →ᵇ ℝ) (β : LeftBoundary) : Measure ℝ :=
  discreteMeasure (boundaryPotential v β)

instance boundaryMeasure_probability (v : ℕ →ᵇ ℝ) (β : LeftBoundary) :
    IsProbabilityMeasure (boundaryMeasure v β) := discreteMeasure_probability _

theorem boundaryMeasure_maximal (v : ℕ →ᵇ ℝ) (β : LeftBoundary) (u : State) :
    vectorMeasure (boundaryJacobi_selfAdjoint v β) u ≪ boundaryMeasure v β :=
  discreteMeasure_maximal (boundaryPotential v β) u

/-- Positivity of the actual boundary operator's maximal scalar spectral density. -/
@[expose] def boundaryACSupport (v : ℕ →ᵇ ℝ) (β : LeftBoundary) : Set ℝ :=
  discreteACSupport (boundaryPotential v β)

theorem ae_boundaryACSupport_eq (v : ℕ →ᵇ ℝ) (β : LeftBoundary) :
    ∀ᵐ E : ℝ ∂volume, E ∈ boundaryACSupport v β ↔ E ∈ discreteACSupport v := by
  cases β with
  | firstSiteZero =>
    filter_upwards [ae_discreteACSupport_tail v] with E he
    exact he.symm
  | robin c =>
    filter_upwards [ae_discreteACSupport_tail (robinPotential v c),
      ae_discreteACSupport_tail v] with E hr hv
    rw [tailPotential_robinPotential] at hr
    exact hr.trans hv.symm

end ACInstability.Discrete
