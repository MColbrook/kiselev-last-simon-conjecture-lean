module

public import ACInstability.Continuum.IntegralGronwall
public import ACInstability.Floquet.InhomogeneousObservability

/-! Forced reconstruction on a finite period. The source is allowed to be
merely L2. These bounds concern actual integral solutions and are used to
connect monodromy defects to the whole-line differential operator.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
namespace ACInstability.Floquet

theorem finite_interval_integral_sq_le (R : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hi : IntervalIntegrable R volume 0 L)
    (hi2 : IntervalIntegrable (fun t => R t ^ 2) volume 0 L) :
    (∫ t in (0 : ℝ)..L, R t) ^ 2 ≤ L * (∫ t in (0 : ℝ)..L, R t ^ 2) := by
  let J := ∫ t in (0 : ℝ)..L, R t
  let I := J / L
  have hp (t : ℝ) : (R t - I) ^ 2 = R t ^ 2 - (2 * I) * R t + I ^ 2 := by ring
  have hn := intervalIntegral.integral_nonneg (μ := volume) hL.le
    (fun t ht => sq_nonneg (R t - I))
  have heq : (∫ t in (0 : ℝ)..L, (R t - I) ^ 2) =
      (∫ t in (0 : ℝ)..L, R t ^ 2) - J ^ 2 / L := by
    simp_rw [hp]
    rw [intervalIntegral.integral_add (hi2.sub (hi.const_mul (2 * I))) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 (hi.const_mul (2 * I)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    change (∫ t in (0 : ℝ)..L, R t ^ 2) - 2 * I * J + (L - 0) * I ^ 2 = _
    dsimp [I]
    field_simp [hL.ne']
    ring
  rw [heq] at hn
  have hh := (div_le_iff₀ hL).mp (sub_nonneg.mp hn)
  simpa only [mul_comm] using hh

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem forced_integral_norm_le (W K : ℝ → H) (R : ℝ → ℝ) (M L : ℝ)
    (hM : 0 ≤ M) (hL : 0 < L) (hR : ∀ s, 0 ≤ R s)
    (hRi : IntervalIntegrable R volume 0 L) (hW : ContinuousOn W (Icc 0 L))
    (heq : ∀ t ∈ Icc 0 L, W t = W 0 + ∫ s in (0 : ℝ)..t, K s)
    (hK : ∀ᵐ s : ℝ, s ∈ Ioc 0 L → ‖K s‖ ≤ M * ‖W s‖ + R s)
    (t : ℝ) (ht : t ∈ Icc 0 L) :
    ‖W t‖ ≤ (‖W 0‖ + ∫ s in (0 : ℝ)..L, R s) * Real.exp (M * t) := by
  let δ := ‖W 0‖ + ∫ s in (0 : ℝ)..L, R s
  have hδ : 0 ≤ δ := add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg hL.le (fun s hs => hR s))
  have hineq (u : ℝ) (hu : u ∈ Icc 0 L) :
      ‖W u‖ ≤ δ + M * (∫ s in (0 : ℝ)..u, ‖W s‖) := by
    have hsub : Icc (0 : ℝ) u ⊆ Icc 0 L := fun s hs => ⟨hs.1, hs.2.trans hu.2⟩
    have hwi : IntervalIntegrable (fun s => M * ‖W s‖) volume 0 u :=
      (continuousOn_const.mul (hW.norm.mono hsub)).intervalIntegrable_of_Icc hu.1
    have hri : IntervalIntegrable R volume 0 u := by
      apply hRi.mono_set
      rw [uIcc_of_le hu.1, uIcc_of_le hL.le]
      exact hsub
    have hbnd : ∀ᵐ s : ℝ, s ∈ Ioc 0 u → ‖K s‖ ≤ M * ‖W s‖ + R s := by
      filter_upwards [hK] with s hs hsu
      exact hs ⟨hsu.1, hsu.2.trans hu.2⟩
    have hn := intervalIntegral.norm_integral_le_of_norm_le hu.1 hbnd (hwi.add hri)
    rw [intervalIntegral.integral_add hwi hri, intervalIntegral.integral_const_mul] at hn
    have hmono := intervalIntegral.integral_mono_interval (μ := volume) (c := 0) (d := L)
      le_rfl hu.1 hu.2 (Eventually.of_forall hR) hRi
    calc
      _ = ‖W 0 + ∫ s in (0 : ℝ)..u, K s‖ := by rw [heq u hu]
      _ ≤ ‖W 0‖ + ‖∫ s in (0 : ℝ)..u, K s‖ := norm_add_le _ _
      _ ≤ ‖W 0‖ + (M * (∫ s in (0 : ℝ)..u, ‖W s‖) + ∫ s in (0 : ℝ)..u, R s) :=
        add_le_add le_rfl hn
      _ ≤ _ := by dsimp [δ]; linarith only [hmono]
  have hh := Continuum.norm_le_exp_of_integral_ineq_on_Icc W 0 L δ M hL.le hW hδ hM hineq t ht
  simpa only [sub_zero] using hh

theorem forced_cell_squared_integral_le (W K : ℝ → H) (R : ℝ → ℝ) (M L : ℝ)
    (hM : 0 ≤ M) (hL : 0 < L) (hR : ∀ s, 0 ≤ R s)
    (hRi : IntervalIntegrable R volume 0 L)
    (hRi2 : IntervalIntegrable (fun s => R s ^ 2) volume 0 L)
    (hW : ContinuousOn W (Icc 0 L))
    (heq : ∀ t ∈ Icc 0 L, W t = W 0 + ∫ s in (0 : ℝ)..t, K s)
    (hK : ∀ᵐ s : ℝ, s ∈ Ioc 0 L → ‖K s‖ ≤ M * ‖W s‖ + R s) :
    (∫ t in (0 : ℝ)..L, ‖W t‖ ^ 2) ≤ 2 * L * Real.exp (2 * M * L) *
      (‖W 0‖ ^ 2 + L * (∫ t in (0 : ℝ)..L, R t ^ 2)) := by
  let J := ∫ s in (0 : ℝ)..L, R s
  let δ := ‖W 0‖ + J
  let D := δ * Real.exp (M * L)
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hL.le (fun s hs => hR s)
  have hδ : 0 ≤ δ := add_nonneg (norm_nonneg _) hJ
  have hD : 0 ≤ D := mul_nonneg hδ (Real.exp_pos _).le
  have hb (t : ℝ) (ht : t ∈ Icc 0 L) : ‖W t‖ ≤ D :=
    (forced_integral_norm_le W K R M L hM hL hR hRi hW heq hK t ht).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 hM)) hδ)
  have hi : IntervalIntegrable (fun t => ‖W t‖ ^ 2) volume 0 L :=
    (hW.norm.pow 2).intervalIntegrable_of_Icc hL.le
  have hbound : (∫ t in (0 : ℝ)..L, ‖W t‖ ^ 2) ≤ L * D ^ 2 := by
    have hm := intervalIntegral.integral_mono_on hL.le hi
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => D ^ 2) volume 0 L)
      (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hm
  have hvar := finite_interval_integral_sq_le R L hL hRi hRi2
  have hquad : δ ^ 2 ≤ 2 * (‖W 0‖ ^ 2 + L * (∫ t in (0 : ℝ)..L, R t ^ 2)) := by
    dsimp [δ]
    nlinarith only [hvar, sq_nonneg (‖W 0‖ - J)]
  have hexp : Real.exp (M * L) ^ 2 = Real.exp (2 * M * L) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    _ ≤ L * D ^ 2 := hbound
    _ = L * Real.exp (2 * M * L) * δ ^ 2 := by dsimp [D]; rw [mul_pow, hexp]; ring
    _ ≤ L * Real.exp (2 * M * L) *
        (2 * (‖W 0‖ ^ 2 + L * (∫ t in (0 : ℝ)..L, R t ^ 2))) :=
      mul_le_mul_of_nonneg_left hquad (mul_nonneg hL.le (Real.exp_pos _).le)
    _ = _ := by ring

theorem forced_zero_endpoint_sq_le (W K : ℝ → H) (R : ℝ → ℝ) (M L : ℝ)
    (hM : 0 ≤ M) (hL : 0 < L) (hR : ∀ s, 0 ≤ R s)
    (hRi : IntervalIntegrable R volume 0 L)
    (hRi2 : IntervalIntegrable (fun s => R s ^ 2) volume 0 L)
    (hW : ContinuousOn W (Icc 0 L)) (hzero : W 0 = 0)
    (heq : ∀ t ∈ Icc 0 L, W t = W 0 + ∫ s in (0 : ℝ)..t, K s)
    (hK : ∀ᵐ s : ℝ, s ∈ Ioc 0 L → ‖K s‖ ≤ M * ‖W s‖ + R s) :
    ‖W L‖ ^ 2 ≤ L * Real.exp (2 * M * L) * (∫ t in (0 : ℝ)..L, R t ^ 2) := by
  have hb := forced_integral_norm_le W K R M L hM hL hR hRi hW heq hK L ⟨hL.le, le_rfl⟩
  rw [hzero, norm_zero, zero_add] at hb
  have hs := pow_le_pow_left₀ (norm_nonneg (W L)) hb 2
  have hvar := finite_interval_integral_sq_le R L hL hRi hRi2
  have hexp : Real.exp (M * L) ^ 2 = Real.exp (2 * M * L) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [mul_pow, hexp] at hs
  calc
    _ ≤ (∫ t in (0 : ℝ)..L, R t) ^ 2 * Real.exp (2 * M * L) := hs
    _ ≤ (L * (∫ t in (0 : ℝ)..L, R t ^ 2)) * Real.exp (2 * M * L) :=
      mul_le_mul_of_nonneg_right hvar (Real.exp_pos _).le
    _ = _ := by ring
end ACInstability.Floquet
