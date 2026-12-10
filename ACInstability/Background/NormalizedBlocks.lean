module

public import ACInstability.Background.DiscreteBlocks
public import ACInstability.Background.Energies

/-! Bounds on the actual background block prefixes in one fixed
energy-dependent basis, uniform in every spatial point of each late block. -/

public section
noncomputable section

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open ACInstability.Transfer

namespace ACInstability.Background

/-- Conjugation by the paper's fixed basis `S(2 cos k)` at every stage. -/
@[expose] def basisConjugate (k : ℝ) (A : Mat2) : Mat2 :=
  (discreteBasis k)⁻¹ * A * discreteBasis k

theorem discreteBasis_isUnit_det (k : ℝ) (hk : Real.sin k ≠ 0) :
    IsUnit (discreteBasis k).det := by
  rw [discreteBasis_det]
  exact isUnit_iff_ne_zero.mpr hk

theorem basisConjugate_mul (k : ℝ) (hk : Real.sin k ≠ 0) (A B : Mat2) :
    basisConjugate k (A * B) = basisConjugate k A * basisConjugate k B := by
  unfold basisConjugate
  symm
  calc
    _ = (discreteBasis k)⁻¹ * A * (discreteBasis k * (discreteBasis k)⁻¹) * B *
        discreteBasis k := by simp only [mul_assoc]
    _ = _ := by
      rw [Matrix.mul_nonsing_inv _ (discreteBasis_isUnit_det k hk)]
      simp only [mul_one, mul_assoc]

theorem basisConjugate_pow (k : ℝ) (hk : Real.sin k ≠ 0) (A : Mat2) (n : ℕ) :
    basisConjugate k (A ^ n) = basisConjugate k A ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, basisConjugate, mul_one,
      Matrix.nonsing_inv_mul _ (discreteBasis_isUnit_det k hk)]
  | succ n ih => rw [pow_succ, basisConjugate_mul k hk, ih, pow_succ]

theorem basisConjugate_free_pow (k : ℝ) (hk : Real.sin k ≠ 0) (n : ℕ) :
    basisConjugate k (discreteFree (2 * Real.cos k) ^ n) = rotation ((n : ℝ) * k) := by
  rw [basisConjugate, mul_assoc, discrete_free_power_conjugacy,
    ← mul_assoc, Matrix.nonsing_inv_mul _ (discreteBasis_isUnit_det k hk), one_mul]

theorem background_prefix_normalized_norm (k : ℝ) (hk : Real.sin k ≠ 0)
    (t len : ℕ) (hlen : len ≤ blockLength t) :
    ‖basisConjugate k (discreteTransferFrom backgroundSite (2 * Real.cos k) (blockStart t) len)‖ =
      ‖normalizedDiscreteCell k (barrierHeight (t + 3)) (period (t + 3) - 1) ^
        (len / period (t + 3))‖ := by
  rw [background_transfer_block_prefix _ _ _ hlen, basisConjugate_mul k hk,
    basisConjugate_free_pow k hk, basisConjugate_pow k hk, norm_rotation_mul]
  rfl

theorem background_block_prefix_bound (k : ℝ) (hk : Real.sin k ≠ 0) (t : ℕ)
    (hphase : Real.sqrt (barrierHeight (t + 3)) ≤ |Real.sin ((period (t + 3) : ℝ) * k)|)
    (hsmall : 4 * (1 / |Real.sin k|) * Real.sqrt (barrierHeight (t + 3)) ≤ 1)
    (len : ℕ) (hlen : len ≤ blockLength t) :
    ‖basisConjugate k (discreteTransferFrom backgroundSite (2 * Real.cos k) (blockStart t) len)‖ ≤
      1 + 4 * (1 / |Real.sin k|) * Real.sqrt (barrierHeight (t + 3)) := by
  rw [background_prefix_normalized_norm k hk t len hlen]
  have hq : (((period (t + 3) - 1 : ℕ) : ℝ) + 1) = (period (t + 3) : ℝ) := by
    have hnat : period (t + 3) - 1 + 1 = period (t + 3) := by
      have := period_pos (t + 3)
      omega
    exact_mod_cast hnat
  have hpower := discreteCell_power_bound k (barrierHeight (t + 3)) |Real.sin k|
    (period (t + 3) - 1) (abs_pos.mpr hk) le_rfl (barrierHeight_pos (t + 3))
    (by simpa only [hq] using hphase) hsmall ((len / period (t + 3) : ℕ) : ℤ)
  simpa only [zpow_natCast] using hpower

/-- For every actual good wave number with nonzero sine, every position of
every sufficiently late background block has the claimed `1+C sqrt λ_j` bound. -/
theorem eventually_background_block_bound (k : ℝ) (hk : Real.sin k ≠ 0)
    (hgood : EventuallyGoodWave k) :
    ∀ᶠ t : ℕ in atTop, ∀ len : ℕ, len ≤ blockLength t →
      ‖basisConjugate k (discreteTransferFrom backgroundSite (2 * Real.cos k) (blockStart t) len)‖ ≤
        1 + 4 * (1 / |Real.sin k|) * Real.sqrt (barrierHeight (t + 3)) := by
  have hsqrt' : Tendsto (fun j : ℕ => Real.sqrt (barrierHeight j)) atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp barrierHeight_tendsto_zero
  have hsqrt : Tendsto (fun j : ℕ => Real.sqrt (barrierHeight j)) atTop (nhds 0) := by
    simpa only [Real.sqrt_zero] using hsqrt'
  have hsmall' : Tendsto (fun j : ℕ => 4 * (1 / |Real.sin k|) * Real.sqrt (barrierHeight j))
      atTop (nhds 0) := by
    simpa only [mul_zero] using hsqrt.const_mul (4 * (1 / |Real.sin k|))
  have hsmall : ∀ᶠ j : ℕ in atTop,
      4 * (1 / |Real.sin k|) * Real.sqrt (barrierHeight j) < 1 :=
    hsmall'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hboth := (tendsto_add_atTop_nat 3).eventually (hgood.and hsmall)
  filter_upwards [hboth] with t ht len hlen
  exact background_block_prefix_bound k hk t ht.1 ht.2.le len hlen

end ACInstability.Background
