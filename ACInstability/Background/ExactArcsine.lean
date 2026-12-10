module

public import ACInstability.Background.SineBadSets
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval

/-! Literal length and period counting in Section 4.3. Inverse sine and
Lebesgue interval-measure identities are reused from the pinned Mathlib.
-/

public noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ACInstability.Background

theorem small_sine_on_half_period (x ε : ℝ) (hx : x ∈ Icc 0 Real.pi)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |Real.sin x| < ε ↔ x < Real.arcsin ε ∨ Real.pi - Real.arcsin ε < x := by
  have ha0 : 0 ≤ Real.arcsin ε := Real.arcsin_nonneg.mpr hε
  have haπ := Real.arcsin_le_pi_div_two ε
  have hsin := Real.sin_arcsin (by linarith : -1 ≤ ε) hε1
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
  by_cases hh : x ≤ Real.pi / 2
  · have hm := Real.strictMonoOn_sin.lt_iff_lt
      (show x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by
        exact ⟨by linarith [hx.1, Real.pi_pos], hh⟩)
      (show Real.arcsin ε ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by
        constructor <;> linarith [Real.pi_pos])
    rw [hsin] at hm
    constructor
    · exact fun h => Or.inl (hm.mp h)
    · rintro (h | h)
      · exact hm.mpr h
      · linarith
  · have hy : Real.pi - x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [hx.1, hx.2, Real.pi_pos]
    have hm := Real.strictMonoOn_sin.lt_iff_lt hy
      (show Real.arcsin ε ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by
        constructor <;> linarith [Real.pi_pos])
    rw [Real.sin_pi_sub, hsin] at hm
    constructor
    · intro h
      exact Or.inr (by linarith [hm.mp h])
    · rintro (h | h)
      · linarith
      · exact hm.mpr (by linarith)

theorem full_sine_period_set (q : ℕ) (hq : 0 < q) (m : ℤ) (ε : ℝ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    {k : ℝ | (m : ℝ) * Real.pi / (q : ℝ) ≤ k ∧
      k < ((m : ℝ) + 1) * Real.pi / (q : ℝ) ∧ |Real.sin ((q : ℝ) * k)| < ε} =
      Ico ((m : ℝ) * Real.pi / (q : ℝ))
        (((m : ℝ) * Real.pi + Real.arcsin ε) / (q : ℝ)) ∪
      Ioo ((((m : ℝ) + 1) * Real.pi - Real.arcsin ε) / (q : ℝ))
        (((m : ℝ) + 1) * Real.pi / (q : ℝ)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have ha0 : 0 ≤ Real.arcsin ε := Real.arcsin_nonneg.mpr hε
  have haπ := Real.arcsin_le_pi_div_two ε
  ext k
  simp only [mem_setOf_eq, mem_union, mem_Ico, mem_Ioo]
  have hs : |Real.sin ((q : ℝ) * k - (m : ℝ) * Real.pi)| =
      |Real.sin ((q : ℝ) * k)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
    norm_num
  constructor
  · rintro ⟨hl, hh, hsin⟩
    have hl' := (div_le_iff₀ hqr).mp hl
    have hh' := (lt_div_iff₀ hqr).mp hh
    have hx : (q : ℝ) * k - (m : ℝ) * Real.pi ∈ Icc 0 Real.pi := by
      constructor <;> nlinarith
    have ht := (small_sine_on_half_period _ ε hx hε hε1).mp (hs ▸ hsin)
    rcases ht with ht | ht
    · exact Or.inl ⟨hl, (lt_div_iff₀ hqr).mpr (by nlinarith)⟩
    · exact Or.inr ⟨(div_lt_iff₀ hqr).mpr (by nlinarith), hh⟩
  · rintro (⟨hl, ht⟩ | ⟨ht, hh⟩)
    · have hl' := (div_le_iff₀ hqr).mp hl
      have ht' := (lt_div_iff₀ hqr).mp ht
      have hh : k < ((m : ℝ) + 1) * Real.pi / (q : ℝ) :=
        (lt_div_iff₀ hqr).mpr (by nlinarith [Real.pi_pos])
      have hx : (q : ℝ) * k - (m : ℝ) * Real.pi ∈ Icc 0 Real.pi := by
        constructor <;> nlinarith [Real.pi_pos]
      refine ⟨hl, hh, ?_⟩
      rw [← hs]
      exact (small_sine_on_half_period _ ε hx hε hε1).mpr (Or.inl (by nlinarith))
    · have hh' := (lt_div_iff₀ hqr).mp hh
      have ht' := (div_lt_iff₀ hqr).mp ht
      have hl : (m : ℝ) * Real.pi / (q : ℝ) ≤ k :=
        (div_le_iff₀ hqr).mpr (by nlinarith [Real.pi_pos])
      have hx : (q : ℝ) * k - (m : ℝ) * Real.pi ∈ Icc 0 Real.pi := by
        constructor <;> nlinarith [Real.pi_pos]
      refine ⟨hl, hh, ?_⟩
      rw [← hs]
      exact (small_sine_on_half_period _ ε hx hε hε1).mpr (Or.inr (by nlinarith))

theorem full_sine_period_volume (q : ℕ) (hq : 0 < q) (m : ℤ) (ε : ℝ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    volume {k : ℝ | (m : ℝ) * Real.pi / (q : ℝ) ≤ k ∧
      k < ((m : ℝ) + 1) * Real.pi / (q : ℝ) ∧ |Real.sin ((q : ℝ) * k)| < ε} =
      ENNReal.ofReal (2 * Real.arcsin ε / (q : ℝ)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have ha0 : 0 ≤ Real.arcsin ε := Real.arcsin_nonneg.mpr hε
  have haπ := Real.arcsin_le_pi_div_two ε
  rw [full_sine_period_set q hq m ε hε hε1]
  have hd : Disjoint
      (Ico ((m : ℝ) * Real.pi / (q : ℝ))
        (((m : ℝ) * Real.pi + Real.arcsin ε) / (q : ℝ)))
      (Ioo ((((m : ℝ) + 1) * Real.pi - Real.arcsin ε) / (q : ℝ))
        (((m : ℝ) + 1) * Real.pi / (q : ℝ))) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have h1 := (lt_div_iff₀ hqr).mp hx.2
    have h2 := (div_lt_iff₀ hqr).mp hy.1
    nlinarith
  rw [measure_union hd measurableSet_Ioo, Real.volume_Ico, Real.volume_Ioo]
  have h1 : (((m : ℝ) * Real.pi + Real.arcsin ε) / (q : ℝ)) -
      (m : ℝ) * Real.pi / (q : ℝ) = Real.arcsin ε / (q : ℝ) := by ring
  have h2 : (((m : ℝ) + 1) * Real.pi / (q : ℝ)) -
      ((((m : ℝ) + 1) * Real.pi - Real.arcsin ε) / (q : ℝ)) =
      Real.arcsin ε / (q : ℝ) := by ring
  rw [h1, h2, ← ENNReal.ofReal_add (div_nonneg ha0 hqr.le) (div_nonneg ha0 hqr.le)]
  congr 1
  ring

/-- The literal arbitrary-interval period count used after the arcsine
length formula. Half-open periods may meet a closed interval at its endpoint. -/
theorem full_sine_period_count (q : ℕ) (hq : 0 < q) (a b : ℝ) (hab : a ≤ b) :
    ((Finset.Icc ⌊(q : ℝ) * a / Real.pi⌋ ⌊(q : ℝ) * b / Real.pi⌋).card : ℝ) ≤
      (q : ℝ) * (b - a) / Real.pi + 2 := by
  have hqr : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hflo : ⌊(q : ℝ) * a / Real.pi⌋ ≤ ⌊(q : ℝ) * b / Real.pi⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hab hqr) Real.pi_pos.le)
  have hc := Int.card_Icc_of_le (a := ⌊(q : ℝ) * a / Real.pi⌋)
    (b := ⌊(q : ℝ) * b / Real.pi⌋) (by omega)
  have hcr : ((Finset.Icc ⌊(q : ℝ) * a / Real.pi⌋
      ⌊(q : ℝ) * b / Real.pi⌋).card : ℝ) =
      (⌊(q : ℝ) * b / Real.pi⌋ : ℝ) + 1 - (⌊(q : ℝ) * a / Real.pi⌋ : ℝ) := by
    exact_mod_cast hc
  rw [hcr]
  have hlo := Int.lt_floor_add_one ((q : ℝ) * a / Real.pi)
  have hhi := Int.floor_le ((q : ℝ) * b / Real.pi)
  have heq : (q : ℝ) * (b - a) / Real.pi =
      (q : ℝ) * b / Real.pi - (q : ℝ) * a / Real.pi := by ring
  rw [heq]
  linarith

/-- Every wave number is covered by its actual full half-open phase period,
and the period index lies in the preceding finite counted range. -/
theorem full_sine_period_cover (q : ℕ) (hq : 0 < q) (a b x : ℝ) (hx : x ∈ Icc a b) :
    ⌊(q : ℝ) * x / Real.pi⌋ ∈
      Finset.Icc ⌊(q : ℝ) * a / Real.pi⌋ ⌊(q : ℝ) * b / Real.pi⌋ ∧
    (⌊(q : ℝ) * x / Real.pi⌋ : ℝ) * Real.pi / (q : ℝ) ≤ x ∧
    x < ((⌊(q : ℝ) * x / Real.pi⌋ : ℝ) + 1) * Real.pi / (q : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Int.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx.1 hqr.le) Real.pi_pos.le)
  · exact Int.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx.2 hqr.le) Real.pi_pos.le)
  · apply (div_le_iff₀ hqr).mpr
    simpa only [mul_comm] using (le_div_iff₀ Real.pi_pos).mp
      (Int.floor_le ((q : ℝ) * x / Real.pi))
  · apply (lt_div_iff₀ hqr).mpr
    simpa only [mul_comm] using (div_lt_iff₀ Real.pi_pos).mp
      (Int.lt_floor_add_one ((q : ℝ) * x / Real.pi))
end ACInstability.Background
