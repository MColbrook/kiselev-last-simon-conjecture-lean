module

public import ACInstability.Potentials.Integrability

/-! Exact spatial block sums, including the background squared cost. -/

public section
noncomputable section

open scoped BigOperators
open MeasureTheory Set Filter

namespace ACInstability

theorem sum_last_site_indicator (q : ℕ) (hq : 0 < q) (c : ℝ) :
    (∑ r ∈ Finset.range q, if (r + 1) % q = 0 then c else 0) = c := by
  rw [Finset.sum_eq_single (q - 1)]
  · have heq : q - 1 + 1 = q := by omega
    simp [heq]
  · intro r hr hne
    have hrq : r < q := Finset.mem_range.mp hr
    have hrq' : r + 1 < q := by omega
    rw [Nat.mod_eq_of_lt hrq']
    simp
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

theorem sum_periodic_last_site (A q : ℕ) (hq : 0 < q) (c : ℝ) :
    (∑ r ∈ Finset.range (A * q), if (r + 1) % q = 0 then c else 0) = (A : ℝ) * c := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hsum : (∑ r ∈ Finset.range q, if (A * q + r + 1) % q = 0 then c else 0) = c := by
      calc
        _ = ∑ r ∈ Finset.range q, if (r + 1) % q = 0 then c else 0 := by
          apply Finset.sum_congr rfl
          intro r hr
          have hmod : (A * q + r + 1) % q = (r + 1) % q := by
            simp [Nat.add_assoc, Nat.add_mod]
          rw [hmod]
        _ = c := sum_last_site_indicator q hq c
    rw [hsum]
    push_cast
    ring

theorem blockLength_eq_period_count (t : ℕ) :
    blockLength t = stepCount (t + 3) ^ 2 * period (t + 3) := by
  unfold blockLength stepLength
  ring

/-- The actual spatial sum of the squared background over block `j=t+3`
is exactly `4^j`, not merely the corresponding parameter expression. -/
theorem background_block_squared_sum (t : ℕ) :
    (∑ r ∈ Finset.range (blockLength t), backgroundSite (blockStart t + r) ^ 2) =
      (4 : ℝ) ^ (t + 3) := by
  calc
    _ = ∑ r ∈ Finset.range (blockLength t),
        if (r + 1) % period (t + 3) = 0 then barrierHeight (t + 3) ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [backgroundSite_at_offset t r (Finset.mem_range.mp hr)]
      split_ifs <;> simp
    _ = ((stepCount (t + 3) ^ 2 : ℕ) : ℝ) * barrierHeight (t + 3) ^ 2 := by
      rw [blockLength_eq_period_count]
      exact sum_periodic_last_site _ _ (period_pos _) _
    _ = _ := by
      push_cast
      exact background_squared_block_cost (t + 3)

theorem background_squared_sum_before_block (t : ℕ) :
    (∑ n ∈ Finset.range (blockStart t), backgroundSite n ^ 2) =
      ∑ k ∈ Finset.range t, (4 : ℝ) ^ (k + 3) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [blockStart_succ, Finset.sum_range_add, ih, Finset.sum_range_succ,
      background_block_squared_sum]

theorem backgroundSite_squared_not_summable :
    ¬ Summable (fun n : ℕ => backgroundSite n ^ 2) := by
  intro hs
  obtain ⟨t, ht⟩ := exists_nat_gt (∑' n : ℕ, backgroundSite n ^ 2)
  have hlower : (t : ℝ) ≤ ∑ n ∈ Finset.range (blockStart t), backgroundSite n ^ 2 := by
    rw [background_squared_sum_before_block]
    calc
      _ = ∑ _k ∈ Finset.range t, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => one_le_pow₀ (by norm_num)
  have hupper := Summable.sum_le_tsum (Finset.range (blockStart t))
    (fun n _ => sq_nonneg (backgroundSite n)) hs
  linarith

theorem continuumBackground_squared_not_integrableOn :
    ¬ IntegrableOn (fun x : ℝ => continuumBackground x ^ 2) (Ici (0 : ℝ)) := by
  intro hi
  have hs := (integrableOn_unit_lift_iff (fun n => backgroundSite n ^ 2)).mp hi
  apply backgroundSite_squared_not_summable
  convert hs using 1
  ext n
  exact (Real.norm_of_nonneg (sq_nonneg _)).symm

end ACInstability
