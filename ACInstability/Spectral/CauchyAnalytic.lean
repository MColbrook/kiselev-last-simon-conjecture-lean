module
public import ACInstability.Spectral.CauchyKernel
public import Mathlib.Analysis.Analytic.Constructions

/-! Analyticity and strict upper-half-plane positivity of the actual Jacobi
spectral Cauchy transform. No boundary or transfer characterization is assumed. -/

public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal BoundedContinuousFunction
namespace ACInstability.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem operatorResolvent_analyticAt (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : 0 < z.im) : AnalyticAt ℂ (operatorResolvent A) z := by
  have hu := operatorDifference_isUnit A hA z hz
  have hinv : AnalyticAt ℂ Ring.inverse (A-z • (1 : H →L[ℂ] H)) := by
    simpa only [hu.unit_spec] using (analyticAt_inverse (𝕜 := ℂ) hu.unit)
  have hshift : AnalyticAt ℂ (fun w : ℂ => A-w • (1 : H →L[ℂ] H)) z :=
    analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  exact hinv.comp (f := fun w : ℂ => A-w • (1 : H →L[ℂ] H)) hshift

theorem vectorMeasure_cauchyTransform_analyticAt (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (u : H) (z : ℂ) (hz : 0 < z.im) :
    AnalyticAt ℂ (cauchyTransform (vectorMeasure hA u)) z := by
  have hr := operatorResolvent_analyticAt A hA z hz
  have he := ((ContinuousLinearMap.apply ℂ H u).analyticAt _).comp hr
  have hi := ((innerSL ℂ u).analyticAt _).comp he
  apply hi.congr
  have hpos : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  filter_upwards [hpos] with w hw
  exact vectorMeasure_cauchyTransform A hA u w hw

theorem lorentzTransform_pos (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : 0 < μ Set.univ) (E : ℝ) {y : ℝ} (hy : 0 < y) :
    0 < lorentzTransform μ E y := by
  have hp (t : ℝ) : 0 < lorentzKernel y (t-E) := by
    unfold lorentzKernel
    positivity
  apply (integral_pos_iff_support_of_nonneg
    (fun t => (hp t).le) (lorentz_integrable μ E hy)).mpr
  have hs : Function.support (fun t => lorentzKernel y (t-E)) = Set.univ := by
    ext t
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (hp t)
  simpa only [hs] using hμ

theorem cauchyTransform_im_pos (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : 0 < μ Set.univ) (z : ℂ) (hz : 0 < z.im) :
    0 < (cauchyTransform μ z).im := by
  have heq : z = (z.re : ℂ)+(z.im : ℂ)*Complex.I := (Complex.re_add_im z).symm
  rw [heq, cauchyTransform_im_eq_lorentz μ z.re hz]
  exact lorentzTransform_pos μ hμ _ hz

theorem discrete_cauchyTransform_analyticAt (v : ℕ →ᵇ ℝ) (z : ℂ) (hz : 0 < z.im) :
    AnalyticAt ℂ (cauchyTransform (discreteMeasure v)) z :=
  vectorMeasure_cauchyTransform_analyticAt (Discrete.jacobi v)
    (Discrete.jacobi_selfAdjoint v) (Discrete.delta 0) z hz

theorem discrete_cauchyTransform_im_pos (v : ℕ →ᵇ ℝ) (z : ℂ) (hz : 0 < z.im) :
    0 < (cauchyTransform (discreteMeasure v) z).im :=
  cauchyTransform_im_pos (discreteMeasure v) (by simp) z hz

end ACInstability.Spectral
