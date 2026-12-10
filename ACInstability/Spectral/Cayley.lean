module
public import ACInstability.Spectral.BoundaryDivergence
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The disk-to-half-plane coordinate change, including transport of null
sets and a fixed nontangential approach to every real energy. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Metric Complex
open scoped Topology ENNReal
namespace ACInstability.Spectral

@[expose] def diskToUpper (w : ℂ) : ℂ := Complex.I*(1+w)/(1-w)
@[expose] def boundaryEnergy (θ : ℝ) : ℝ := -Real.sin θ/(1-Real.cos θ)
@[expose] def boundaryAngle (E : ℝ) : ℝ := Real.pi+2*Real.arctan E

theorem diskToUpper_im (w : ℂ) :
    (diskToUpper w).im = (1-Complex.normSq w)/Complex.normSq (1-w) := by
  simp [diskToUpper, div_eq_mul_inv, Complex.mul_im, Complex.mul_re,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  ring

theorem diskToUpper_re (w : ℂ) :
    (diskToUpper w).re = -2*w.im/Complex.normSq (1-w) := by
  simp [diskToUpper, div_eq_mul_inv, Complex.mul_im, Complex.mul_re,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  ring

theorem diskToUpper_den_ne (w : ℂ) (hw : ‖w‖<1) : 1-w ≠ 0 := by
  intro h
  have he : w=1 := (sub_eq_zero.mp h).symm
  simpa only [he, norm_one, lt_self_iff_false] using hw

theorem diskToUpper_pos (w : ℂ) (hw : ‖w‖<1) : 0<(diskToUpper w).im := by
  rw [diskToUpper_im]
  have hn : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  exact div_pos (sub_pos.mpr hn) (Complex.normSq_pos.mpr (diskToUpper_den_ne w hw))

theorem diskToUpper_analytic (w : ℂ) (hw : ‖w‖<1) : AnalyticAt ℂ diskToUpper w := by
  exact (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
    (analyticAt_const.sub analyticAt_id) (diskToUpper_den_ne w hw)

theorem boundaryEnergy_den_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*Real.pi)) :
    0<1-Real.cos θ := by
  have hn : Real.cos θ ≠ 1 := by
    intro h
    have hz := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos, hθ.1]) hθ.2).mp h
    linarith [hθ.1]
  exact sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one θ) hn)

theorem boundaryEnergy_differentiableOn :
    DifferentiableOn ℝ boundaryEnergy (Ioo 0 (2*Real.pi)) := by
  intro θ hθ
  exact ((Real.differentiable_sin θ).neg.div
    ((differentiableAt_const (c:=1)).sub (Real.differentiable_cos θ))
    (ne_of_gt (boundaryEnergy_den_pos hθ))).differentiableWithinAt

theorem boundaryEnergy_image_null {s : Set ℝ}
    (hs : s ⊆ Ioo 0 (2*Real.pi)) (hnull : volume s=0) :
    volume (boundaryEnergy '' s)=0 := by
  have h := (boundaryEnergy_differentiableOn.mono hs).hausdorffMeasure_image_eq_zero
    (d:=1) (by norm_num) (by simpa only [hausdorffMeasure_real] using hnull)
  simpa only [hausdorffMeasure_real] using h

theorem boundaryAngle_mem (E : ℝ) : boundaryAngle E ∈ Ioo 0 (2*Real.pi) := by
  constructor <;> dsimp [boundaryAngle]
  · linarith [Real.neg_pi_div_two_lt_arctan E]
  · linarith [Real.arctan_lt_pi_div_two E]

theorem boundaryEnergy_angle (E : ℝ) : boundaryEnergy (boundaryAngle E)=E := by
  have hq : 1+E^2 ≠ 0 := by positivity
  have hsqrt : (Real.sqrt (1+E^2))^2=1+E^2 := Real.sq_sqrt (by positivity)
  have hn : Real.sqrt (1+E^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  simp only [boundaryEnergy, boundaryAngle, Real.sin_add, Real.cos_add,
    Real.sin_pi, Real.cos_pi, zero_mul, neg_one_mul, zero_sub, sub_neg_eq_add,
    Real.sin_two_mul, Real.cos_two_mul, Real.sin_arctan, Real.cos_arctan]
  field_simp
  nlinarith

theorem upper_add_I_ne_zero (z : ℂ) (hz : 0<z.im) : z+Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at hi
  linarith

theorem upper_add_I_norm_ge_one (z : ℂ) (hz : 0<z.im) : 1≤‖z+Complex.I‖ := by
  have h := Complex.abs_im_le_norm (z+Complex.I)
  rw [Complex.add_im, Complex.I_im, abs_of_pos (by linarith)] at h
  linarith

theorem upper_reciprocal_norm_le_one (z : ℂ) (hz : 0<z.im) :
    ‖(z+Complex.I)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (upper_add_I_norm_ge_one z hz)

theorem tendsto_upper_reciprocal_zero {z : ℕ → ℂ}
    (hz : Tendsto (fun n => ‖z n‖) atTop atTop) :
    Tendsto (fun n => (z n+Complex.I)⁻¹) atTop (𝓝 0) := by
  have hlow (n : ℕ) : ‖z n‖-1 ≤ ‖z n+Complex.I‖ := by
    simpa only [norm_neg, Complex.norm_I, sub_neg_eq_add] using norm_sub_norm_le (z n) (-Complex.I)
  have ht : Tendsto (fun n => ‖z n+Complex.I‖) atTop atTop :=
    tendsto_atTop_mono hlow (tendsto_atTop.2 (fun a =>
      (tendsto_atTop.1 hz (a+1)).mono (fun n hn => by linarith)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp ht

/-- A Herglotz function has no infinite radial boundary value on a set of
positive Lebesgue measure. The radius sequence is shared by all energies. -/
theorem ae_not_tendsto_norm_atTop_of_upper_analytic
    (m : ℂ → ℂ)
    (hm : ∀ z : ℂ, 0<z.im → AnalyticAt ℂ m z)
    (hpos : ∀ z : ℂ, 0<z.im → 0<(m z).im)
    (r : ℕ → ℝ) (hr : ∀ n, |r n|<1) :
    ∀ᵐ E ∂volume,
      ¬ Tendsto (fun n => ‖m (diskToUpper (circleMap 0 (r n) (boundaryAngle E)))‖)
        atTop atTop := by
  let f : ℂ → ℂ := fun w => (m (diskToUpper w)+Complex.I)⁻¹
  have hf : AnalyticOnNhd ℂ f (ball 0 1) := by
    intro w hw
    have hw' : ‖w‖<1 := by simpa only [mem_ball, dist_zero_right] using hw
    exact (((hm _ (diskToUpper_pos w hw')).comp
      (diskToUpper_analytic w hw')).add analyticAt_const).inv
        (upper_add_I_ne_zero _ (hpos _ (diskToUpper_pos w hw')))
  have hne : ∀ w ∈ ball (0:ℂ) 1, f w ≠ 0 := by
    intro w hw
    have hw' : ‖w‖<1 := by simpa only [mem_ball, dist_zero_right] using hw
    exact inv_ne_zero (upper_add_I_ne_zero _ (hpos _ (diskToUpper_pos w hw')))
  have hb : ∀ w ∈ ball (0:ℂ) 1, ‖f w‖≤1 := by
    intro w hw
    have hw' : ‖w‖<1 := by simpa only [mem_ball, dist_zero_right] using hw
    exact upper_reciprocal_norm_le_one _ (hpos _ (diskToUpper_pos w hw'))
  have ha := ae_not_tendsto_zero_of_analytic_nonzero_bounded f 1 hf hne (by norm_num) hb r hr
  let s : Set ℝ := {θ | θ∈Ioo 0 (2*Real.pi) ∧
    Tendsto (fun n => ‖m (diskToUpper (circleMap 0 (r n) θ))‖) atTop atTop}
  have hs : volume s=0 := by
    have hs' : ∀ᵐ θ ∂volume, θ∉s := by
      have ha' := (ae_restrict_iff' measurableSet_Ioc).mp ha
      filter_upwards [ha'] with θ hθ hsθ
      exact (hθ ⟨hsθ.1.1, hsθ.1.2.le⟩)
        (tendsto_upper_reciprocal_zero hsθ.2)
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hs'
  have hnull := boundaryEnergy_image_null (s:=s) (fun _ hx => hx.1) hs
  apply ae_iff.mpr
  apply measure_mono_null _ hnull
  intro E hE
  simp only [Set.mem_setOf_eq, not_not] at hE
  exact ⟨boundaryAngle E, ⟨boundaryAngle_mem E, hE⟩, boundaryEnergy_angle E⟩
end ACInstability.Spectral
