module

public import ACInstability.Potentials.Sites
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Summability and divergent first mass of the actual spatial sequence. -/

public section
noncomputable section

open scoped BigOperators
open Filter

namespace ACInstability

theorem perturbation_block_power_sum_le (p : ℝ) (hp : 0 ≤ p) (t : ℕ) :
    (∑ r ∈ Finset.range (blockLength t), perturbationSite (blockStart t + r) ^ p) ≤
      lpCost p (t + 3) := by
  calc
    _ ≤ ∑ _r ∈ Finset.range (blockLength t), height (t + 3) ^ p := by
      apply Finset.sum_le_sum
      intro r hr
      have hr' := Finset.mem_range.mp hr
      have hb := perturbationSite_le_height (blockStart t + r)
      rw [blockIndex_add_offset t r hr'] at hb
      exact Real.rpow_le_rpow (perturbationSite_nonneg _) hb hp
    _ = lpCost p (t + 3) := by
      rw [← blockBudget_eq_lpCost]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      unfold blockLength blockBudget stepLength
      push_cast
      ring

theorem perturbation_sum_before_block_le (p : ℝ) (hp : 0 ≤ p) (t : ℕ) :
    (∑ n ∈ Finset.range (blockStart t), perturbationSite n ^ p) ≤
      ∑ k ∈ Finset.range t, lpCost p (k + 3) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [blockStart_succ, Finset.sum_range_add, Finset.sum_range_succ]
    exact add_le_add ih (perturbation_block_power_sum_le p hp t)

/-- The actual spatial perturbation, rather than just its budget sequence,
belongs to every real-power summability class with `p>1`. -/
theorem perturbationSite_rpow_summable (p : ℝ) (hp : 1 < p) :
    Summable (fun n : ℕ => perturbationSite n ^ p) := by
  have hcost : Summable (fun t : ℕ => lpCost p (t + 3)) :=
    (summable_nat_add_iff 3).mpr (lpCost_summable p hp)
  apply summable_of_sum_range_le (fun n => Real.rpow_nonneg (perturbationSite_nonneg n) p)
    (c := ∑' t : ℕ, lpCost p (t + 3))
  intro N
  calc
    _ ≤ ∑ n ∈ Finset.range (blockStart N), perturbationSite n ^ p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (index_le_blockStart N))
      intro i _ _
      exact Real.rpow_nonneg (perturbationSite_nonneg i) p
    _ ≤ ∑ k ∈ Finset.range N, lpCost p (k + 3) :=
      perturbation_sum_before_block_le p (by linarith) N
    _ ≤ _ := Summable.sum_le_tsum _ (fun k _ => lpCost_nonneg p (k + 3)) hcost

theorem perturbation_block_mass_lower (t : ℕ) :
    (t : ℝ) ≤ ∑ r ∈ Finset.range (blockLength t), perturbationSite (blockStart t + r) := by
  have hlower : (blockLength t : ℝ) * stepDrop (t + 3) ≤
      ∑ r ∈ Finset.range (blockLength t), perturbationSite (blockStart t + r) := by
    calc
      _ = ∑ _r ∈ Finset.range (blockLength t), stepDrop (t + 3) := by
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro r hr
        have hb := stepDrop_le_perturbationSite (blockStart t + r)
        rw [blockIndex_add_offset t r (Finset.mem_range.mp hr)] at hb
        exact hb
  have hmass : (blockLength t : ℝ) * stepDrop (t + 3) =
      (stepCount (t + 3) : ℝ) * (t + 3) := by
    unfold blockLength
    push_cast
    rw [mul_assoc, stepLength_mul_stepDrop]
    push_cast
    rfl
  rw [hmass] at hlower
  have hm : (1 : ℝ) ≤ stepCount (t + 3) := by exact_mod_cast stepCount_pos (t + 3)
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  nlinarith

/-- The nonnegative actual perturbation has divergent first mass. -/
theorem perturbationSite_not_summable : ¬ Summable perturbationSite := by
  intro hs
  obtain ⟨t, ht⟩ := exists_nat_gt (∑' n : ℕ, perturbationSite n)
  have hlower : (t : ℝ) ≤ ∑ n ∈ Finset.range (blockStart (t + 1)), perturbationSite n := by
    rw [blockStart_succ, Finset.sum_range_add]
    have hprefix : 0 ≤ ∑ n ∈ Finset.range (blockStart t), perturbationSite n :=
      Finset.sum_nonneg fun n _ => perturbationSite_nonneg n
    linarith [perturbation_block_mass_lower t]
  have hupper : (∑ n ∈ Finset.range (blockStart (t + 1)), perturbationSite n) ≤
      ∑' n : ℕ, perturbationSite n :=
    Summable.sum_le_tsum _ (fun n _ => perturbationSite_nonneg n) hs
  linarith

end ACInstability
