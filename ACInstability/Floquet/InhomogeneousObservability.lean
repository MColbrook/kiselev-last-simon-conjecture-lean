module

public import ACInstability.Continuum.MeasurableObservability

/-! Observation for forced integral solutions. The forcing majorant is only
assumed square integrable; no continuity of the right-hand side is imposed.
This supports the genuine whole-line Floquet resolvent argument.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
namespace ACInstability.Floquet
open Continuum

theorem unit_integral_sq_le_of_integrable (R : ℝ → ℝ)
    (hi : IntervalIntegrable R volume 0 1)
    (hi2 : IntervalIntegrable (fun t => R t ^ 2) volume 0 1) :
    (∫ t in (0 : ℝ)..1, R t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, R t ^ 2 := by
  let I := ∫ t in (0 : ℝ)..1, R t
  have hp (t : ℝ) : (R t - I) ^ 2 = R t ^ 2 - (2 * I) * R t + I ^ 2 := by ring
  have hn := intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (fun t ht => sq_nonneg (R t - I))
  have heq : (∫ t in (0 : ℝ)..1, (R t - I) ^ 2) =
      (∫ t in (0 : ℝ)..1, R t ^ 2) - I ^ 2 := by
    simp_rw [hp]
    rw [intervalIntegral.integral_add (hi2.sub (hi.const_mul (2 * I))) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 (hi.const_mul (2 * I)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    change (∫ t in (0 : ℝ)..1, R t ^ 2) - 2 * I * I + (1 - 0) * I ^ 2 = _
    ring
  rw [heq] at hn
  exact sub_nonneg.mp hn

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem forced_remainder_bound (F G K : ℝ → H) (R : ℝ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hR : ∀ s, 0 ≤ R s) (hRi : IntervalIntegrable R volume 0 1)
    (hFc : ContinuousOn F (Icc (0 : ℝ) 1))
    (hGc : ContinuousOn G (Icc (0 : ℝ) 1))
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, F t = F 0 + ∫ s in (0 : ℝ)..t, G s)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, G t = G 0 + ∫ s in (0 : ℝ)..t, K s)
    (hK : ∀ᵐ s : ℝ, s ∈ Ioc (0 : ℝ) 1 → ‖K s‖ ≤ M * ‖F s‖ + R s)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖F t - F 0 - t • G 0‖ ≤
      M * (∫ s in (0 : ℝ)..1, ‖F s‖) + ∫ s in (0 : ℝ)..1, R s := by
  let C := M * (∫ s in (0 : ℝ)..1, ‖F s‖) + ∫ s in (0 : ℝ)..1, R s
  have hC : 0 ≤ C := add_nonneg
    (mul_nonneg hM (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)))
    (intervalIntegral.integral_nonneg (by norm_num) (fun s hs => hR s))
  have hsub {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) 1 :=
    fun _ hu => ⟨hu.1, hu.2.trans hs.2⟩
  have hFpart {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      IntervalIntegrable (fun r => M * ‖F r‖) volume 0 s :=
    (continuousOn_const.mul (hFc.norm.mono (hsub hs))).intervalIntegrable_of_Icc hs.1
  have hRpart {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : IntervalIntegrable R volume 0 s := by
    apply hRi.mono_set
    rw [uIcc_of_le hs.1, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hsub hs
  have hb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖G s - G 0‖ ≤ C := by
    rw [hG s hs, add_sub_cancel_left]
    have hbnd : ∀ᵐ r : ℝ, r ∈ Ioc (0 : ℝ) s → ‖K r‖ ≤ M * ‖F r‖ + R r := by
      filter_upwards [hK] with r hr hrs
      exact hr ⟨hrs.1, hrs.2.trans hs.2⟩
    have hn := intervalIntegral.norm_integral_le_of_norm_le hs.1 hbnd
      ((hFpart hs).add (hRpart hs))
    rw [intervalIntegral.integral_add (hFpart hs) (hRpart hs),
      intervalIntegral.integral_const_mul] at hn
    have hmonoF := intervalIntegral.integral_mono_interval (μ := volume) (c := 0) (d := 1)
      le_rfl hs.1 hs.2 (Eventually.of_forall (fun r => norm_nonneg (F r)))
      (hFc.norm.intervalIntegrable_of_Icc (by norm_num))
    have hmonoR := intervalIntegral.integral_mono_interval (μ := volume) (c := 0) (d := 1)
      le_rfl hs.1 hs.2 (Eventually.of_forall hR) hRi
    exact hn.trans (add_le_add (mul_le_mul_of_nonneg_left hmonoF hM) hmonoR)
  have heq : F t - F 0 - t • G 0 = ∫ s in (0 : ℝ)..t, (G s - G 0) := by
    rw [intervalIntegral.integral_sub
      ((hGc.mono (hsub ht)).intervalIntegrable_of_Icc ht.1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => G 0) volume 0 t),
      intervalIntegral.integral_const, sub_zero, hF t ht]
    module
  rw [heq]
  have hh : ‖∫ s in (0 : ℝ)..t, (G s - G 0)‖ ≤ C * |t - (0 : ℝ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => by
      rw [uIoc_of_le ht.1] at hs
      exact hb s ⟨hs.1.le, hs.2.trans ht.2⟩)
  rw [sub_zero, abs_of_nonneg ht.1] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left ht.2 hC).trans_eq (mul_one C))

/-- A genuine L2-forcing observation estimate for integral solutions. -/
theorem forced_unit_interval_observability (F G K : ℝ → H) (R : ℝ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hR : ∀ s, 0 ≤ R s)
    (hRi : IntervalIntegrable R volume 0 1)
    (hRi2 : IntervalIntegrable (fun s => R s ^ 2) volume 0 1)
    (hFc : ContinuousOn F (Icc (0 : ℝ) 1))
    (hGc : ContinuousOn G (Icc (0 : ℝ) 1))
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, F t = F 0 + ∫ s in (0 : ℝ)..t, G s)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, G t = G 0 + ∫ s in (0 : ℝ)..t, K s)
    (hK : ∀ᵐ s : ℝ, s ∈ Ioc (0 : ℝ) 1 → ‖K s‖ ≤ M * ‖F s‖ + R s) :
    ‖F 0‖ ^ 2 + ‖G 0‖ ^ 2 ≤ 1024 * (1 + M) ^ 2 *
      ((∫ s in (0 : ℝ)..1, ‖F s‖ ^ 2) + ∫ s in (0 : ℝ)..1, R s ^ 2) := by
  let I := ∫ s in (0 : ℝ)..1, ‖F s‖
  let J := ∫ s in (0 : ℝ)..1, R s
  let C := M * I + J
  let L := I + C
  have hi := hFc.norm.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg (by norm_num) (fun s hs => hR s)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL : 0 ≤ L := add_nonneg hI hC
  have hlin (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖F 0 + s • G 0‖ ≤ ‖F s‖ + C := by
    have heq : F 0 + s • G 0 = F s - (F s - F 0 - s • G 0) := by module
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl
      (forced_remainder_bound F G K R M hM hR hRi hFc hGc hF hG hK s hs))
  have hmean (W : ℝ → H)
      (hW : ∀ s ∈ Icc (0 : ℝ) 1, ‖W s‖ ≤ ‖F s‖ + C) :
      ‖∫ s in (0 : ℝ)..1, W s‖ ≤ L := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
      (Eventually.of_forall (fun s hs => hW s ⟨hs.1.le, hs.2⟩)) (hi.add intervalIntegrable_const)
    have heq : (∫ s in (0 : ℝ)..1, ‖F s‖ + C) = L := by
      rw [intervalIntegral.integral_add hi intervalIntegrable_const, intervalIntegral.integral_const]
      change I + (1 - 0) * C = I + C
      ring
    exact hh.trans_eq heq
  have h0 := hmean (fun s => F 0 + s • G 0) hlin
  have h1 := hmean (fun s => s • (F 0 + s • G 0)) (fun s hs => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans
      (by simpa only [one_mul] using hlin s hs))
  have hstate := initial_state_bound_of_affine_moments (F 0) (G 0) L hL h0 h1
  have hvarF := unit_interval_integral_sq_le_integral_sq (fun s => ‖F s‖) hFc.norm
  have hvarR := unit_integral_sq_le_of_integrable R hRi hRi2
  let X := ∫ s in (0 : ℝ)..1, ‖F s‖ ^ 2
  let Y := ∫ s in (0 : ℝ)..1, R s ^ 2
  have hX : 0 ≤ X := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hY : 0 ≤ Y := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hquad : L ^ 2 ≤ 2 * (1 + M) ^ 2 * I ^ 2 + 2 * J ^ 2 := by
    dsimp [L, C]
    nlinarith only [sq_nonneg ((1 + M) * I - J)]
  have hM1 : 1 ≤ (1 + M) ^ 2 := by nlinarith [sq_nonneg M]
  calc
    _ ≤ 424 * L ^ 2 := hstate
    _ ≤ 848 * ((1 + M) ^ 2 * I ^ 2 + J ^ 2) := by nlinarith only [hquad]
    _ ≤ 848 * ((1 + M) ^ 2 * X + Y) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (mul_le_mul_of_nonneg_left hvarF (sq_nonneg _)) hvarR
    _ ≤ 848 * ((1 + M) ^ 2 * (X + Y)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hM1 hY]
    _ ≤ 1024 * ((1 + M) ^ 2 * (X + Y)) :=
      mul_le_mul_of_nonneg_right (by norm_num : (848 : ℝ) ≤ 1024)
        (mul_nonneg (sq_nonneg _) (add_nonneg hX hY))
    _ = _ := by dsimp [X, Y]; ring
end ACInstability.Floquet
