module

public import ACInstability.Background.SineBadSets

/-! Borel--Cantelli for the paper's actual stage parameters, not for a
hypothetical family of exceptional sets. -/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter

namespace ACInstability.Background

theorem sqrt_barrierHeight_summable :
    Summable (fun j : ℕ => Real.sqrt (barrierHeight j)) := by
  have hratio : ‖Real.sqrt (1 / 2 : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_nonneg (1 / 2 : ℝ)]
  have hs := summable_geometric_of_norm_lt_one hratio
  have heq (j : ℕ) : Real.sqrt (barrierHeight j) = Real.sqrt (1 / 2 : ℝ) ^ j := by
    have hleft : Real.sqrt (barrierHeight j) ^ 2 = barrierHeight j :=
      Real.sq_sqrt (barrierHeight_pos j).le
    have hright : (Real.sqrt (1 / 2 : ℝ) ^ j) ^ 2 = (1 / 2 : ℝ) ^ j := by
      rw [← pow_mul, Nat.mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num)]
    have hheight : barrierHeight j = (1 / 2 : ℝ) ^ j := by
      simp only [barrierHeight, one_div_pow]
    rw [← hheight] at hright
    nlinarith [Real.sqrt_nonneg (barrierHeight j), pow_nonneg (Real.sqrt_nonneg (1 / 2 : ℝ)) j]
  exact hs.congr fun j => (heq j).symm

/-- The actual stage-`j` bad wave-number set in Section 4.3. -/
@[expose] def stageBadWaveSet (R : ℝ) (j : ℕ) : Set ℝ :=
  sineBadSet R (period j) (Real.sqrt (barrierHeight j))

theorem stageBadWaveSet_volume_le (R : ℝ) (hR : 0 ≤ R) (j : ℕ) :
    volume (stageBadWaveSet R j) ≤
      ENNReal.ofReal ((R + 2 * Real.pi) * Real.sqrt (barrierHeight j)) :=
  sineBadSet_volume_le R hR (period j) (period_pos j)
    (Real.sqrt (barrierHeight j)) (Real.sqrt_nonneg _)

theorem stageBadWaveSet_volume_tsum_ne_top (R : ℝ) (hR : 0 ≤ R) :
    (∑' j : ℕ, volume (stageBadWaveSet R j)) ≠ ∞ := by
  let budget : ℕ → ℝ≥0 := fun j =>
    ⟨(R + 2 * Real.pi) * Real.sqrt (barrierHeight j), by positivity⟩
  have hbudget : Summable (fun j : ℕ => (budget j : ℝ)) :=
    sqrt_barrierHeight_summable.mul_left (R + 2 * Real.pi)
  have hbudgetNN : Summable budget := NNReal.summable_coe.mp hbudget
  have hfinite : (∑' j : ℕ, (budget j : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.tsum_coe_ne_top_iff_summable.mpr hbudgetNN
  apply ne_top_of_le_ne_top hfinite
  apply ENNReal.tsum_le_tsum
  intro j
  rw [ENNReal.coe_nnreal_eq]
  exact stageBadWaveSet_volume_le R hR j

/-- Almost every wave number in `[0,R]` satisfies the exact good-sine
inequality for every sufficiently late stage. -/
theorem ae_eventually_wave_good_on_interval (R : ℝ) (hR : 0 ≤ R) :
    ∀ᵐ k : ℝ ∂volume, k ∈ Icc 0 R →
      ∀ᶠ j : ℕ in atTop, Real.sqrt (barrierHeight j) ≤ |Real.sin ((period j : ℝ) * k)| := by
  have hBC := ae_eventually_notMem (μ := volume) (stageBadWaveSet_volume_tsum_ne_top R hR)
  filter_upwards [hBC] with k hk hK
  filter_upwards [hk] with j hj
  apply le_of_not_gt
  intro hbad
  exact hj ⟨hK.1, hK.2, hbad⟩

/-- The actual Borel--Cantelli conclusion holds at almost every positive wave
number, simultaneously over all compact wave-number intervals. -/
theorem ae_eventually_wave_good :
    ∀ᵐ k : ℝ ∂volume, 0 ≤ k →
      ∀ᶠ j : ℕ in atTop, Real.sqrt (barrierHeight j) ≤ |Real.sin ((period j : ℝ) * k)| := by
  have hall : ∀ᵐ k : ℝ ∂volume, ∀ N : ℕ, k ∈ Icc 0 (N : ℝ) →
      ∀ᶠ j : ℕ in atTop, Real.sqrt (barrierHeight j) ≤ |Real.sin ((period j : ℝ) * k)| :=
    ae_all_iff.mpr fun N => ae_eventually_wave_good_on_interval (N : ℝ) (Nat.cast_nonneg N)
  filter_upwards [hall] with k hk hk0
  obtain ⟨N, hN⟩ := exists_nat_gt k
  exact hk N ⟨hk0, hN.le⟩

end ACInstability.Background
