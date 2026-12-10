/- Scalar-moment argument adapted from Yao Xu's AndersonAC/Spectral/Resolution.lean
at commit 51e7e5f40bbbe47e6be3f05eb0baac3081b12969, Apache-2.0.
The underlying spectral construction is the attributed TauCeti port. -/
module

public import ACInstability.Spectral.Vendor.PVM
public import ACInstability.Operators.Discrete
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal BoundedContinuousFunction
namespace ACInstability.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

/-- The actual vector spectral measure of a bounded self-adjoint operator. -/
@[expose] def vectorMeasure (hA : IsSelfAdjoint A) (u : H) : Measure ℝ :=
  (TauCeti.BorelCalculus.boundedPVM hA).diag u

instance vectorMeasure_finite (hA : IsSelfAdjoint A) (u : H) :
    IsFiniteMeasure (vectorMeasure hA u) := by
  unfold vectorMeasure
  infer_instance

theorem vectorMeasure_eq_map (hA : IsSelfAdjoint A) (u : H) :
    vectorMeasure hA u = Measure.map (TauCeti.BorelCalculus.reCoord (T := A))
      (TauCeti.BorelCalculus.diagMeasure hA.isStarNormal u) :=
  TauCeti.BorelCalculus.boundedPVM_diag hA u

theorem vectorMeasure_univ (hA : IsSelfAdjoint A) (u : H) :
    vectorMeasure hA u Set.univ = ENNReal.ofReal (‖u‖ ^ 2) := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  exact (TauCeti.BorelCalculus.boundedPVM hA).diag_univ_toReal u

theorem vectorMeasure_integrable_moment (hA : IsSelfAdjoint A) (u : H) (n : ℕ) :
    Integrable (fun t : ℝ => t ^ n) (vectorMeasure hA u) := by
  rw [vectorMeasure_eq_map]
  apply (integrable_map_measure (continuous_id.pow n).aestronglyMeasurable
    TauCeti.BorelCalculus.measurable_reCoord.aemeasurable).mpr
  exact TauCeti.BorelCalculus.integrable_of_continuous hA.isStarNormal u
    ⟨fun w => TauCeti.BorelCalculus.reCoord w ^ n,
      (Complex.continuous_re.comp continuous_subtype_val).pow n⟩

theorem vectorMeasure_null_iff_projection_zero (hA : IsSelfAdjoint A)
    (u : H) (B : Set ℝ) (hB : MeasurableSet B) :
    vectorMeasure hA u B = 0 ↔
      (TauCeti.BorelCalculus.boundedPVM hA).proj B hB u = 0 := by
  have hnorm : ‖(TauCeti.BorelCalculus.boundedPVM hA).proj B hB u‖ ^ 2 =
      (vectorMeasure hA u).real B :=
    (TauCeti.BorelCalculus.boundedPVM hA).norm_sq_proj_apply B hB u
  constructor
  · intro hnull
    rw [Measure.real, hnull, ENNReal.toReal_zero] at hnorm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · intro hp
    have hz : (vectorMeasure hA u).real B = 0 := by
      rw [← hnorm, hp, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact (measureReal_eq_zero_iff (μ := vectorMeasure hA u) (s := B)).mp hz

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

/-- Every moment of the vector spectral measure is the corresponding operator
moment, establishing its ordinary spectral-measure interpretation. -/
theorem vectorMeasure_moment (hA : IsSelfAdjoint A) (u : H) (n : ℕ) :
    ∫ t : ℝ, t ^ n ∂vectorMeasure hA u = (inner ℂ u ((A ^ n) u)).re := by
  rw [vectorMeasure_eq_map]
  let r : C(spectrum ℂ A, ℝ) :=
    ⟨fun w => (w : ℂ).re, Complex.continuous_re.comp continuous_subtype_val⟩
  let g : C(spectrum ℂ A, ℝ) := r ^ n
  have hsymbol : TauCeti.BorelCalculus.ofRealLM g =
      ((ContinuousMap.id ℂ).restrict (spectrum ℂ A)) ^ n := by
    ext w
    change (((w : ℂ).re ^ n : ℝ) : ℂ) = (w : ℂ) ^ n
    push_cast
    rw [← hA.mem_spectrum_eq_re w.property]
  have hcfc : cfcHom hA.isStarNormal (TauCeti.BorelCalculus.ofRealLM g) = A ^ n := by
    rw [hsymbol, map_pow, cfcHom_id]
  calc
    ∫ t : ℝ, t ^ n ∂Measure.map (TauCeti.BorelCalculus.reCoord (T := A))
        (TauCeti.BorelCalculus.diagMeasure hA.isStarNormal u) =
      ∫ w, TauCeti.BorelCalculus.reCoord w ^ n
        ∂TauCeti.BorelCalculus.diagMeasure hA.isStarNormal u :=
      MeasureTheory.integral_map TauCeti.BorelCalculus.measurable_reCoord.aemeasurable
        ((continuous_id.pow n).aestronglyMeasurable)
    _ = ∫ w, g w ∂TauCeti.BorelCalculus.diagMeasure hA.isStarNormal u := rfl
    _ = (inner ℂ u (cfcHom hA.isStarNormal (TauCeti.BorelCalculus.ofRealLM g) u)).re :=
      TauCeti.BorelCalculus.integral_diagMeasure_ofReal hA.isStarNormal u g
    _ = _ := by rw [hcfc]

/-- Dirichlet scalar spectral measure at the first lattice site. Maximality is
proved separately from the unit-off-diagonal cyclicity argument. -/
@[expose] def discreteMeasure (v : ℕ →ᵇ ℝ) : Measure ℝ :=
  vectorMeasure (Discrete.jacobi_selfAdjoint v) (Discrete.delta 0)

instance discreteMeasure_finite (v : ℕ →ᵇ ℝ) : IsFiniteMeasure (discreteMeasure v) := by
  unfold discreteMeasure
  infer_instance

instance discreteMeasure_probability (v : ℕ →ᵇ ℝ) : IsProbabilityMeasure (discreteMeasure v) := by
  constructor
  change vectorMeasure (Discrete.jacobi_selfAdjoint v) (Discrete.delta 0) Set.univ = 1
  rw [vectorMeasure_univ]
  simp [Discrete.delta, lp.norm_single]

/-- The first-site measure has maximal spectral type: every actual vector
spectral measure is absolutely continuous with respect to it. This is proved
using the Jacobi recurrence and spectral projections, rather than assumed. -/
theorem discreteMeasure_maximal (v : ℕ →ᵇ ℝ) (u : Discrete.State) :
    vectorMeasure (Discrete.jacobi_selfAdjoint v) u ≪ discreteMeasure v := by
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hnull
  let P := (TauCeti.BorelCalculus.boundedPVM (Discrete.jacobi_selfAdjoint v)).proj B hB
  have hfirst : P (Discrete.delta 0) = 0 :=
    (vectorMeasure_null_iff_projection_zero (Discrete.jacobi_selfAdjoint v)
      (Discrete.delta 0) B hB).mp hnull
  have hcomm : Discrete.jacobi v * P = P * Discrete.jacobi v :=
    TauCeti.BorelCalculus.boundedPVM_proj_comm (Discrete.jacobi_selfAdjoint v) B hB
  have hzero : P = 0 :=
    Discrete.eq_zero_of_commute_jacobi_kill_first v P hcomm hfirst
  apply (vectorMeasure_null_iff_projection_zero (Discrete.jacobi_selfAdjoint v) u B hB).mpr
  change P u = 0
  rw [hzero, ContinuousLinearMap.zero_apply]

/-- Positivity set of the density of the absolutely continuous part of the
actual Dirichlet scalar spectral measure, relative to Lebesgue measure.
Sets of this kind are compared modulo Lebesgue-null sets in the paper. -/
@[expose] def discreteACSupport (v : ℕ →ᵇ ℝ) : Set ℝ :=
  {E | 0 < (discreteMeasure v).rnDeriv (volume : Measure ℝ) E}

theorem discreteACSupport_measurable (v : ℕ →ᵇ ℝ) :
    MeasurableSet (discreteACSupport v) := by
  unfold discreteACSupport
  exact measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)

end ACInstability.Spectral
