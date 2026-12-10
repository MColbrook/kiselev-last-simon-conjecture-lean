/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ACInstability.Continuum.IntegralODE

/-! Integral Gronwall with the exact exponential constant. Only the scalar
primitive of the continuous norm is differentiated. The original Banach
curve needs no pointwise derivative, so the estimate applies to genuine
bounded measurable-coefficient integral solutions. The scalar differential
comparison is Mathlib's kernel-checked theorem by Yury Kudryashov. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
namespace ACInstability.Continuum
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

omit [NormedSpace ℝ H] [CompleteSpace H] in
theorem norm_le_exp_of_integral_ineq
    (F : ℝ→H) (hFc : Continuous F) (a b δ K : ℝ) (hδ : 0≤δ) (hK : 0≤K)
    (hineq : ∀ t∈Icc a b, ‖F t‖≤δ+K*(∫ s in a..t, ‖F s‖)) :
    ∀ t∈Icc a b, ‖F t‖≤δ*Real.exp (K*(t-a)) := by
  let g : ℝ→ℝ := fun t => δ+K*(∫ s in a..t, ‖F s‖)
  have hd (t : ℝ) : HasDerivAt g (K*‖F t‖) t := by
    exact (((hFc.norm.integral_hasStrictDerivAt a t).hasDerivAt.const_mul K).const_add δ)
  have hc : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hg0 : ‖g a‖≤δ := by simp only [g,intervalIntegral.integral_same,mul_zero,add_zero,
    Real.norm_of_nonneg hδ,le_refl]
  have hle (t : ℝ) : g t≤‖g t‖ := by
    simpa only [Real.norm_eq_abs] using le_abs_self (g t)
  have hb (t : ℝ) (ht : t∈Ico a b) : ‖K*‖F t‖‖≤K*‖g t‖+0 := by
    rw [Real.norm_of_nonneg (mul_nonneg hK (norm_nonneg _)),add_zero]
    exact (mul_le_mul_of_nonneg_left (hineq t ⟨ht.1,ht.2.le⟩) hK).trans
      (mul_le_mul_of_nonneg_left (hle t) hK)
  intro t ht
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le hc.continuousOn
    (fun s _ => (hd s).hasDerivWithinAt) hg0 hb t ht
  rw [gronwallBound_ε0] at hh
  exact (hineq t ht).trans ((hle t).trans hh)

theorem norm_le_exp_of_integral_ineq_on_Icc
    (F : ℝ→H) (a b δ K : ℝ) (hab : a≤b)
    (hFc : ContinuousOn F (Icc a b)) (hδ : 0≤δ) (hK : 0≤K)
    (hineq : ∀ t∈Icc a b, ‖F t‖≤δ+K*(∫ s in a..t, ‖F s‖)) :
    ∀ t∈Icc a b, ‖F t‖≤δ*Real.exp (K*(t-a)) := by
  let f : C(Icc a b,H) :=
    ⟨fun t => F t.1,hFc.comp_continuous continuous_subtype_val (fun t => t.property)⟩
  let G := IntegralODE.extendCurve hab f
  have he (t : ℝ) (ht : t∈Icc a b) : G t=F t :=
    IntegralODE.extendCurve_of_mem hab f ht
  have hg (t : ℝ) (ht : t∈Icc a b) :
      ‖G t‖≤δ+K*(∫ s in a..t, ‖G s‖) := by
    rw [he t ht]
    convert hineq t ht using 1
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    change ‖G s‖=‖F s‖
    rw [he s ⟨hs.1,hs.2.trans ht.2⟩]
  have hh := norm_le_exp_of_integral_ineq G (IntegralODE.continuous_extendCurve hab f)
    a b δ K hδ hK hg
  intro t ht
  simpa only [he t ht] using hh t ht
end ACInstability.Continuum
