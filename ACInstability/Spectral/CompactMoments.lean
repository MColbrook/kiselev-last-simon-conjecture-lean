module
public import ACInstability.Spectral.BandMultipliers
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Genuine finite compact-band moments and domination. Integrability is
recorded explicitly, in addition to the norm-square integral identities. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Spectral

theorem compact_norm_sq_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (R : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    IntegrableOn (fun t => ‖f t‖^2) (Icc (-R) R) μ :=
  (hf.norm.pow 2).integrableOn_Icc

theorem compact_weighted_norm_sq_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (R : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    IntegrableOn (fun t => (1+t^2)*‖f t‖^2) (Icc (-R) R) μ :=
  ((continuous_const.add (continuous_id.pow 2)).mul (hf.norm.pow 2)).integrableOn_Icc

theorem compact_norm_sq_moment_le_weighted
    (ν μ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hν : ν ≤ μ) (R : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ t in Icc (-R) R, ‖f t‖^2 ∂ν) ≤
      ∫ t : ℝ, (Icc (-R) R).indicator (fun t => (1+t^2)*‖f t‖^2) t ∂μ := by
  rw [integral_indicator measurableSet_Icc]
  apply (integral_mono_measure (Measure.restrict_mono le_rfl hν)
    (Filter.Eventually.of_forall (fun t => sq_nonneg ‖f t‖))
    (compact_norm_sq_integrable μ R f hf)).trans
  apply integral_mono (compact_norm_sq_integrable μ R f hf)
    (compact_weighted_norm_sq_integrable μ R f hf)
  intro t
  nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖f t‖)]

end ACInstability.Spectral

namespace ACInstability.Continuum.CayleyRealization
open ACInstability.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)

theorem compact_boundary_moment_le (ν : Measure ℝ) [IsFiniteMeasure ν]
    (u : H) (hν : ν ≤ C.realPVM.diag u) (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ t in Icc (-R) R, ‖f t‖^2 ∂ν) ≤
      ‖C.bandMultiplier R f hf (C.bandBoundaryVector R hR u)‖^2 := by
  rw [← C.bandBoundaryVector_weighted_moment R hR f hf u]
  exact compact_norm_sq_moment_le_weighted ν (C.realPVM.diag u) hν R f hf

end ACInstability.Continuum.CayleyRealization
