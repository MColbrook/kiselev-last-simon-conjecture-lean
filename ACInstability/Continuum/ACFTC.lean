/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.IntegralRegularity

/-! A Banach-valued absolutely-continuous FTC when the prescribed derivative
has a continuous representative. Only that representative is differentiated;
the original curve is allowed to have merely an a.e. derivative. This is used
after the measurable potential cancels in the interaction-picture equation. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace ACInstability.IntegralODE
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem integral_eq_sub_of_ac_hasDerivAt_ae_continuous
    {a b : ℝ} (hab : a≤b) (F g : ℝ → H)
    (hF : AbsolutelyContinuousOnInterval F a b) (hgc : ContinuousOn g (Icc a b))
    (hd : ∀ᵐ x : ℝ, x∈Icc a b → HasDerivAt F (g x) x) :
    (∫ s in a..b,g s)=F b-F a := by
  let f : C(Icc a b,H) :=
    ⟨fun t => g t.1,hgc.comp_continuous continuous_subtype_val (fun t => t.property)⟩
  let G := extendCurve hab f
  have hGc : Continuous G := continuous_extendCurve hab f
  let P : ℝ → H := fun t => ∫ s in a..t,G s
  have hP (x : ℝ) : HasDerivAt P (G x) x :=
    (hGc.integral_hasStrictDerivAt a x).hasDerivAt
  have hlip : LipschitzWith ⟨‖f‖,norm_nonneg _⟩ P := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,Real.dist_eq]
    change ‖(∫ s in a..x,G s)-(∫ s in a..y,G s)‖≤_
    rw [intervalIntegral.integral_interval_sub_left (hGc.intervalIntegrable a x)
      (hGc.intervalIntegrable a y)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s _hs => norm_extendCurve_le hab f s)
  have hPac : AbsolutelyContinuousOnInterval P a b :=
    hlip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hD : AbsolutelyContinuousOnInterval (fun t => F t-P t) a b := hF.sub hPac
  have hD' : ∀ᵐ x : ℝ, x∈uIcc a b → HasDerivAt (fun t => F t-P t) 0 x := by
    filter_upwards [hd] with x hx hxab
    rw [uIcc_of_le hab] at hxab
    have he : G x=g x := extendCurve_of_mem hab f hxab
    convert (hx hxab).sub (hP x) using 1
    rw [he,sub_self]
  obtain ⟨C,hC⟩ := hD.const_of_ae_hasDerivAt_zero hD'
  have ha := hC a (by rw [uIcc_of_le hab];exact ⟨le_rfl,hab⟩)
  have hb := hC b (by rw [uIcc_of_le hab];exact ⟨hab,le_rfl⟩)
  have hPa : P a=0 := by simp [P]
  have hPeq : P b=∫ s in a..b,g s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact extendCurve_of_mem hab f hs
  rw [hPa,sub_zero] at ha
  rw [hPeq] at hb
  have he : F b-(∫ s in a..b,g s)=F a := hb.trans ha.symm
  have h : F b=F a+∫ s in a..b,g s := (sub_eq_iff_eq_add).mp he
  rw [h]
  abel
end ACInstability.IntegralODE
