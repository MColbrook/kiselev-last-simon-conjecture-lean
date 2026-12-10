/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.Observability

/-! Unit-interval observation for genuine integral solutions with bounded
measurable second-order coefficients. The constant is the same explicit
512 bound used in the paper's unit-cell implementation. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory

namespace ACInstability.Continuum
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem second_order_remainder_bound_of_integral
    (F G K : ℝ→H) (M : ℝ) (hM : 0≤M)
    (hFc : ContinuousOn F (Icc (0:ℝ) 1))
    (hGc : ContinuousOn G (Icc (0:ℝ) 1))
    (hF : ∀ t∈Icc (0:ℝ) 1, F t=F 0+∫ s in (0:ℝ)..t, G s)
    (hG : ∀ t∈Icc (0:ℝ) 1, G t=G 0+∫ s in (0:ℝ)..t, K s)
    (hK : ∀ᵐ s : ℝ, s∈Ioc (0:ℝ) 1 → ‖K s‖≤M*‖F s‖)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    ‖F t-F 0-t • G 0‖≤M*(∫ s in (0:ℝ)..1, ‖F s‖) := by
  let C := M*(∫ s in (0:ℝ)..1, ‖F s‖)
  have hC : 0≤C := mul_nonneg hM
    (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _))
  have hsub {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : Icc (0:ℝ) s⊆Icc (0:ℝ) 1 :=
    fun _ hu => ⟨hu.1,hu.2.trans hs.2⟩
  have hb (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖G s-G 0‖≤C := by
    rw [hG s hs,add_sub_cancel_left]
    have hpart : IntervalIntegrable (fun r => M*‖F r‖) volume 0 s :=
      (continuousOn_const.mul (hFc.norm.mono (hsub hs))).intervalIntegrable_of_Icc hs.1
    have hbnd : ∀ᵐ r : ℝ, r∈Ioc (0:ℝ) s → ‖K r‖≤M*‖F r‖ := by
      filter_upwards [hK] with r hr hrs
      exact hr ⟨hrs.1,hrs.2.trans hs.2⟩
    have hn := intervalIntegral.norm_integral_le_of_norm_le hs.1 hbnd hpart
    rw [intervalIntegral.integral_const_mul] at hn
    have hm := intervalIntegral.integral_mono_interval (μ:=volume) (c:=0) (d:=1) le_rfl hs.1 hs.2
      (Eventually.of_forall (fun r => norm_nonneg (F r)))
      (hFc.norm.intervalIntegrable_of_Icc (by norm_num))
    exact hn.trans (mul_le_mul_of_nonneg_left hm hM)
  have heq : F t-F 0-t • G 0=∫ s in (0:ℝ)..t, (G s-G 0) := by
    rw [intervalIntegral.integral_sub
      ((hGc.mono (hsub ht)).intervalIntegrable_of_Icc ht.1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => G 0) volume 0 t),
      intervalIntegral.integral_const,sub_zero,hF t ht]
    module
  rw [heq]
  have hbound : ‖∫ s in (0:ℝ)..t, (G s-G 0)‖≤C*|t-(0:ℝ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      exact hb s ⟨hs.1.le,hs.2.trans ht.2⟩)
  rw [sub_zero,abs_of_nonneg ht.1] at hbound
  exact hbound.trans ((mul_le_mul_of_nonneg_left ht.2 hC).trans_eq (mul_one C))

theorem unit_interval_observability_of_integral
    (F G K : ℝ→H) (M : ℝ) (hM : 0≤M)
    (hFc : ContinuousOn F (Icc (0:ℝ) 1))
    (hGc : ContinuousOn G (Icc (0:ℝ) 1))
    (hF : ∀ t∈Icc (0:ℝ) 1, F t=F 0+∫ s in (0:ℝ)..t, G s)
    (hG : ∀ t∈Icc (0:ℝ) 1, G t=G 0+∫ s in (0:ℝ)..t, K s)
    (hK : ∀ᵐ s : ℝ, s∈Ioc (0:ℝ) 1 → ‖K s‖≤M*‖F s‖) :
    ‖F 0‖^2+‖G 0‖^2≤512*(1+M)^2*(∫ s in (0:ℝ)..1, ‖F s‖^2) :=
  unit_cell_observability_of_remainder (F 0) (G 0) F M hM hFc
    (fun s hs => second_order_remainder_bound_of_integral F G K M hM hFc hGc hF hG hK s hs)
end ACInstability.Continuum
