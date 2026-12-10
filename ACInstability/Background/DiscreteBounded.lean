module

public import ACInstability.Background.NormalizedBlocks

/-! Uniform boundedness in actual spatial position of the constructed
unperturbed discrete fundamental matrices at almost every free-band energy. -/

public section
noncomputable section

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open ACInstability.Transfer

namespace ACInstability.Background

theorem basisConjugate_recover (k : ℝ) (hk : Real.sin k ≠ 0) (A : Mat2) :
    A = discreteBasis k * basisConjugate k A * (discreteBasis k)⁻¹ := by
  unfold basisConjugate
  symm
  calc
    _ = (discreteBasis k * (discreteBasis k)⁻¹) * A *
        (discreteBasis k * (discreteBasis k)⁻¹) := by simp only [mul_assoc]
    _ = A := by rw [Matrix.mul_nonsing_inv _ (discreteBasis_isUnit_det k hk)]; simp

/-- The summable `1+C sqrt λ_j` bounds control all actual block products and
the final incomplete period, including the finitely many initial bad blocks. -/
theorem background_normalized_transfer_bounded (k : ℝ) (hk : Real.sin k ≠ 0)
    (hgood : EventuallyGoodWave k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖basisConjugate k (discreteTransfer backgroundSite (2 * Real.cos k) n)‖ ≤ C := by
  let delta : ℕ → ℝ := fun t => 4 * (1 / |Real.sin k|) * Real.sqrt (barrierHeight (t + 3))
  have hdelta : ∀ t, 0 ≤ delta t := by intro t; unfold delta; positivity
  have hsum : Summable delta :=
    ((summable_nat_add_iff 3).mpr sqrt_barrierHeight_summable).mul_left (4 * (1 / |Real.sin k|))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (eventually_background_block_bound k hk hgood)
  let K : ℝ := 1 + ∑ n ∈ Finset.range (blockStart J + 1),
    ‖basisConjugate k (discreteTransfer backgroundSite (2 * Real.cos k) n)‖
  have hKpos : 0 < K := by unfold K; positivity
  have hKbound (n : ℕ) (hn : n ≤ blockStart J) :
      ‖basisConjugate k (discreteTransfer backgroundSite (2 * Real.cos k) n)‖ ≤ K := by
    have hsingle : ‖basisConjugate k (discreteTransfer backgroundSite (2 * Real.cos k) n)‖ ≤
        ∑ i ∈ Finset.range (blockStart J + 1),
          ‖basisConjugate k (discreteTransfer backgroundSite (2 * Real.cos k) i)‖ :=
      Finset.single_le_sum
        (f := fun i : ℕ => ‖basisConjugate k (discreteTransfer backgroundSite (2 * Real.cos k) i)‖)
        (s := Finset.range (blockStart J + 1))
        (fun i _ => norm_nonneg (basisConjugate k (discreteTransfer backgroundSite (2 * Real.cos k) i)))
        (Finset.mem_range.mpr (by omega : n < blockStart J + 1))
    dsimp [K]
    linarith
  have hboundary : ∀ t : ℕ, J ≤ t →
      ‖basisConjugate k (discreteTransfer backgroundSite (2 * Real.cos k) (blockStart t))‖ ≤
        K * Real.exp (∑ r ∈ Finset.range t, delta r) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      exact (hKbound _ le_rfl).trans (by
        have hexp : 1 ≤ Real.exp (∑ r ∈ Finset.range J, delta r) :=
          Real.one_le_exp_iff.mpr (Finset.sum_nonneg fun r _ => hdelta r)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hKpos.le)
    | succ t ht ih =>
      rw [blockStart_succ, discreteTransfer_concat, basisConjugate_mul k hk]
      calc
        _ ≤ ‖basisConjugate k (discreteTransferFrom backgroundSite (2 * Real.cos k)
            (blockStart t) (blockLength t))‖ *
            ‖basisConjugate k (discreteTransfer backgroundSite (2 * Real.cos k) (blockStart t))‖ :=
          norm_mul_le _ _
        _ ≤ (1 + delta t) * (K * Real.exp (∑ r ∈ Finset.range t, delta r)) :=
          mul_le_mul (hJ t ht (blockLength t) le_rfl) ih (norm_nonneg _) (by positivity)
        _ ≤ Real.exp (delta t) * (K * Real.exp (∑ r ∈ Finset.range t, delta r)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa only [add_comm] using Real.add_one_le_exp (delta t)
        _ = _ := by rw [Finset.sum_range_succ, Real.exp_add]; ring
  have htotal : 0 ≤ ∑' t : ℕ, delta t := tsum_nonneg hdelta
  have hbudget (t : ℕ) : (∑ r ∈ Finset.range t, delta r) ≤ ∑' r : ℕ, delta r :=
    Summable.sum_le_tsum _ (fun r _ => hdelta r) hsum
  refine ⟨K * Real.exp (∑' t : ℕ, delta t), mul_pos hKpos (Real.exp_pos _), ?_⟩
  intro n
  by_cases hlate : J ≤ blockIndex n
  · have hconcat := discreteTransfer_concat backgroundSite (2 * Real.cos k)
      (blockStart (blockIndex n)) (blockOffset n)
    rw [← site_eq_start_add_offset n] at hconcat
    rw [hconcat, basisConjugate_mul k hk]
    calc
      _ ≤ ‖basisConjugate k (discreteTransferFrom backgroundSite (2 * Real.cos k)
          (blockStart (blockIndex n)) (blockOffset n))‖ *
          ‖basisConjugate k (discreteTransfer backgroundSite (2 * Real.cos k)
            (blockStart (blockIndex n)))‖ := norm_mul_le _ _
      _ ≤ (1 + delta (blockIndex n)) *
          (K * Real.exp (∑ r ∈ Finset.range (blockIndex n), delta r)) :=
        mul_le_mul (hJ _ hlate _ (blockOffset_lt n).le) (hboundary _ hlate)
          (norm_nonneg _) (by positivity)
      _ ≤ Real.exp (delta (blockIndex n)) *
          (K * Real.exp (∑ r ∈ Finset.range (blockIndex n), delta r)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [add_comm] using Real.add_one_le_exp (delta (blockIndex n))
      _ = K * Real.exp (∑ r ∈ Finset.range (blockIndex n + 1), delta r) := by
        rw [Finset.sum_range_succ, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_monotone (hbudget _)) hKpos.le
  · have hlt : blockIndex n + 1 ≤ J := by omega
    have hstart := blockStart_strictMono.monotone hlt
    have hnend := site_lt_block_end n
    have hnear : n ≤ blockStart J := by omega
    exact (hKbound n hnear).trans (by
      have hexp : 1 ≤ Real.exp (∑' r : ℕ, delta r) := Real.one_le_exp_iff.mpr htotal
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hKpos.le)

/-- The actual, unnormalised background transfer matrices are bounded in
position at each good wave number. The norm is exactly Euclidean operator norm. -/
theorem background_discrete_transfer_bounded_at_wave (k : ℝ) (hk : Real.sin k ≠ 0)
    (hgood : EventuallyGoodWave k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖discreteTransfer backgroundSite (2 * Real.cos k) n‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := background_normalized_transfer_bounded k hk hgood
  refine ⟨1 + ‖discreteBasis k‖ * C * ‖(discreteBasis k)⁻¹‖, by positivity, ?_⟩
  intro n
  calc
    _ = ‖discreteBasis k * basisConjugate k (discreteTransfer backgroundSite (2 * Real.cos k) n) *
        (discreteBasis k)⁻¹‖ := congrArg norm (basisConjugate_recover k hk _)
    _ ≤ (‖discreteBasis k‖ *
        ‖basisConjugate k (discreteTransfer backgroundSite (2 * Real.cos k) n)‖) *
        ‖(discreteBasis k)⁻¹‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (‖discreteBasis k‖ * C) * ‖(discreteBasis k)⁻¹‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ _ := by linarith

/-- The full source claim of background transfer boundedness in the discrete
model, for the actual constructed potential and almost every actual energy. -/
theorem ae_background_discrete_transfer_bounded :
    ∀ᵐ E : ℝ ∂volume, E ∈ Ioo (-2 : ℝ) 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖discreteTransfer backgroundSite E n‖ ≤ C := by
  filter_upwards [ae_eventually_discrete_energy_good] with E hE hband
  let k := Real.arccos (E / 2)
  have hkpos : 0 < k := Real.arccos_pos.mpr (by linarith [hband.2])
  have hkpi : k < Real.pi := Real.arccos_lt_pi.mpr (by linarith [hband.1])
  have hsin : Real.sin k ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hkpos hkpi).ne'
  have henergy : 2 * Real.cos k = E := by
    rw [show k = Real.arccos (E / 2) from rfl, Real.cos_arccos (by linarith [hband.1])
      (by linarith [hband.2])]
    ring
  have h := background_discrete_transfer_bounded_at_wave k hsin (hE hband)
  simpa only [henergy] using h

end ACInstability.Background
