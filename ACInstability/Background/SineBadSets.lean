module

public import ACInstability.Construction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Lean.Elab.Tactic.Omega

/-! The actual exceptional sine sets used for the background transfer bounds.
The finite cover below gives a bound uniform in the integer period length. -/

public section
noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Set Filter

namespace ACInstability.Background

/-- The actual small-sine set on a bounded nonnegative wave-number interval. -/
@[expose] def sineBadSet (R : ℝ) (q : ℕ) (ε : ℝ) : Set ℝ :=
  {k | 0 ≤ k ∧ k ≤ R ∧ |Real.sin ((q : ℝ) * k)| < ε}

/-- Jordan's inequality locates every small sine value near a multiple of π. -/
theorem small_sine_near_nat_pi (x ε : ℝ) (hx : 0 ≤ x)
    (hsin : |Real.sin x| < ε) :
    ∃ n : ℕ, n ≤ ⌊x / Real.pi⌋₊ + 1 ∧
      |x - (n : ℝ) * Real.pi| ≤ Real.pi / 2 * ε := by
  let n := ⌊x / Real.pi⌋₊
  let t := x - (n : ℝ) * Real.pi
  have hxpi : 0 ≤ x / Real.pi := div_nonneg hx Real.pi_pos.le
  have hnlo := (Nat.floor_le hxpi)
  have hnhi := Nat.lt_floor_add_one (x / Real.pi)
  have ht0 : 0 ≤ t := by
    have h := (le_div_iff₀ Real.pi_pos).mp hnlo
    dsimp [t, n]
    linarith
  have htpi : t < Real.pi := by
    have h := (div_lt_iff₀ Real.pi_pos).mp hnhi
    dsimp [t, n]
    linarith
  have habssin : |Real.sin t| = |Real.sin x| := by
    dsimp [t]
    rw [Real.sin_sub_nat_mul_pi, abs_mul, abs_pow]
    norm_num
  have hsinpos : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi.le
  have hsint : Real.sin t < ε := by rw [← habssin, abs_of_nonneg hsinpos] at hsin; exact hsin
  by_cases hhalf : t ≤ Real.pi / 2
  · refine ⟨n, by omega, ?_⟩
    have hjordan := Real.mul_le_sin ht0 hhalf
    have hscaled := mul_le_mul_of_nonneg_left hjordan (Real.pi_pos.le)
    have hpinz : Real.pi ≠ 0 := Real.pi_pos.ne'
    dsimp [t] at ht0 ⊢
    rw [abs_of_nonneg ht0]
    field_simp at hscaled
    nlinarith [Real.pi_pos]
  · refine ⟨n + 1, by omega, ?_⟩
    have hu0 : 0 ≤ Real.pi - t := by linarith
    have huhalf : Real.pi - t ≤ Real.pi / 2 := by linarith
    have hjordan := Real.mul_le_sin hu0 huhalf
    rw [Real.sin_pi_sub] at hjordan
    have hscaled := mul_le_mul_of_nonneg_left hjordan Real.pi_pos.le
    have hpinz : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hxneg : x - ((n + 1 : ℕ) : ℝ) * Real.pi ≤ 0 := by
      dsimp [t] at htpi
      push_cast
      linarith
    rw [abs_of_nonpos hxneg]
    field_simp at hscaled
    dsimp [t] at hscaled
    push_cast
    nlinarith [Real.pi_pos]

@[expose] def sineCoverCount (R : ℝ) (q : ℕ) : ℕ := ⌊(q : ℝ) * R / Real.pi⌋₊ + 2

@[expose] def sineCoverRadius (q : ℕ) (ε : ℝ) : ℝ := Real.pi / 2 * ε / (q : ℝ)

@[expose] def sineCoverInterval (q : ℕ) (ε : ℝ) (n : ℕ) : Set ℝ :=
  Icc ((n : ℝ) * Real.pi / (q : ℝ) - sineCoverRadius q ε)
    ((n : ℝ) * Real.pi / (q : ℝ) + sineCoverRadius q ε)

theorem sineBadSet_subset_cover (R : ℝ) (q : ℕ) (hq : 0 < q) (ε : ℝ) :
    sineBadSet R q ε ⊆ ⋃ n ∈ Finset.range (sineCoverCount R q), sineCoverInterval q ε n := by
  intro k hk
  obtain ⟨hk0, hkR, hsin⟩ := hk
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨n, hn, hdist⟩ := small_sine_near_nat_pi ((q : ℝ) * k) ε (mul_nonneg hqr.le hk0) hsin
  have hfloor : ⌊(q : ℝ) * k / Real.pi⌋₊ ≤ ⌊(q : ℝ) * R / Real.pi⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkR hqr.le) Real.pi_pos.le)
  have hncount : n < sineCoverCount R q := by unfold sineCoverCount; omega
  refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨Finset.mem_range.mpr hncount, ?_⟩⟩
  have heq : (q : ℝ) * k - (n : ℝ) * Real.pi =
      (q : ℝ) * (k - (n : ℝ) * Real.pi / (q : ℝ)) := by field_simp
  rw [heq, abs_mul, abs_of_pos hqr] at hdist
  have hdist' : |k - (n : ℝ) * Real.pi / (q : ℝ)| ≤ sineCoverRadius q ε := by
    unfold sineCoverRadius
    apply (le_div_iff₀ hqr).mpr
    nlinarith
  obtain ⟨hlower, hupper⟩ := abs_le.mp hdist'
  exact ⟨by linarith, by linarith⟩

/-- A uniform explicit version of the paper's `O_K(ε)` exceptional-set bound. -/
theorem sineBadSet_volume_le (R : ℝ) (hR : 0 ≤ R) (q : ℕ) (hq : 0 < q)
    (ε : ℝ) (hε : 0 ≤ ε) :
    volume (sineBadSet R q ε) ≤ ENNReal.ofReal ((R + 2 * Real.pi) * ε) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hrad : 0 ≤ sineCoverRadius q ε := by unfold sineCoverRadius; positivity
  have hvolume (n : ℕ) : volume (sineCoverInterval q ε n) =
      ENNReal.ofReal (2 * sineCoverRadius q ε) := by
    rw [sineCoverInterval, Real.volume_Icc]
    congr 1
    ring
  have hN : (sineCoverCount R q : ℝ) ≤ (q : ℝ) * R / Real.pi + 2 := by
    unfold sineCoverCount
    push_cast
    have hfloor := Nat.floor_le (div_nonneg (mul_nonneg hqr.le hR) Real.pi_pos.le)
    linarith
  calc
    _ ≤ volume (⋃ n ∈ Finset.range (sineCoverCount R q), sineCoverInterval q ε n) :=
      measure_mono (sineBadSet_subset_cover R q hq ε)
    _ ≤ ∑ n ∈ Finset.range (sineCoverCount R q), volume (sineCoverInterval q ε n) :=
      measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal ((sineCoverCount R q : ℝ) * (2 * sineCoverRadius q ε)) := by
      simp_rw [hvolume]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ((q : ℝ) * R / Real.pi + 2) * (2 * sineCoverRadius q ε) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
        _ = R * ε + (2 * Real.pi * ε) / (q : ℝ) := by
          unfold sineCoverRadius
          field_simp
        _ ≤ R * ε + 2 * Real.pi * ε :=
          add_le_add le_rfl (div_le_self (by positivity : 0 ≤ 2 * Real.pi * ε) hqone)
        _ = _ := by ring

end ACInstability.Background
