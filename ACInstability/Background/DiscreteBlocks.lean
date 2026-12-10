module

public import ACInstability.Potentials
public import ACInstability.Transfers.Recurrence
public import ACInstability.Transfers.DiscreteCell

/-! Identification of actual background block transfers with the paper's
one-barrier periodic cells. All spatial endpoints are the constructed integers. -/

public section
noncomputable section

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open ACInstability.Transfer

namespace ACInstability.Background

theorem discreteTransferFrom_free_interval (v : ℕ → ℝ) (E : ℝ) (a n : ℕ)
    (hzero : ∀ i, i < n → v (a + i) = 0) :
    discreteTransferFrom v E a n = discreteFree E ^ n := by
  induction n with
  | zero => simp [discreteTransferFrom]
  | succ n ih =>
    rw [discreteTransferFrom, hzero n (by omega), sub_zero,
      ih (fun i hi => hzero i (by omega)), pow_succ']

theorem discreteTransferFrom_single_barrier (v : ℕ → ℝ) (E l : ℝ) (a q : ℕ)
    (hq : 0 < q) (hshape : ∀ i, i < q → v (a + i) = if i + 1 = q then l else 0) :
    discreteTransferFrom v E a q = discreteCell E l (q - 1) := by
  have hlast : v (a + (q - 1)) = l := by
    rw [hshape (q - 1) (by omega)]
    simp [Nat.sub_add_cancel hq]
  have hfree : ∀ i, i < q - 1 → v (a + i) = 0 := by
    intro i hi
    rw [hshape i (by omega)]
    simp [show i + 1 ≠ q by omega]
  conv_lhs => rw [show q = (q - 1) + 1 by omega]
  rw [discreteTransferFrom, hlast, discreteTransferFrom_free_interval v E a (q - 1) hfree]
  rfl

theorem backgroundSite_period_shape (t r i : ℕ)
    (hr : r < stepCount (t + 3) ^ 2) (hi : i < period (t + 3)) :
    backgroundSite ((blockStart t + r * period (t + 3)) + i) =
      if i + 1 = period (t + 3) then barrierHeight (t + 3) else 0 := by
  have hfirst : r * period (t + 3) + i < (r + 1) * period (t + 3) := by
    rw [Nat.succ_mul]
    omega
  have hsecond : (r + 1) * period (t + 3) ≤ stepCount (t + 3) ^ 2 * period (t + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  have hoff : r * period (t + 3) + i < blockLength t := by
    rw [blockLength_eq_period_count]
    exact hfirst.trans_le hsecond
  rw [Nat.add_assoc, backgroundSite_at_offset t _ hoff]
  have hmod : (r * period (t + 3) + i + 1) % period (t + 3) =
      (i + 1) % period (t + 3) := by simp [Nat.add_assoc, Nat.add_mod]
  rw [hmod]
  by_cases hlast : i + 1 = period (t + 3)
  · simp [hlast]
  · have hi' : i + 1 < period (t + 3) := by omega
    rw [Nat.mod_eq_of_lt hi']
    simp [hlast]

theorem background_transfer_one_period (E : ℝ) (t r : ℕ)
    (hr : r < stepCount (t + 3) ^ 2) :
    discreteTransferFrom backgroundSite E (blockStart t + r * period (t + 3)) (period (t + 3)) =
      discreteCell E (barrierHeight (t + 3)) (period (t + 3) - 1) := by
  apply discreteTransferFrom_single_barrier _ _ _ _ _ (period_pos _)
  exact fun i hi => backgroundSite_period_shape t r i hr hi

theorem background_transfer_complete_periods (E : ℝ) (t r : ℕ)
    (hr : r ≤ stepCount (t + 3) ^ 2) :
    discreteTransferFrom backgroundSite E (blockStart t) (r * period (t + 3)) =
      discreteCell E (barrierHeight (t + 3)) (period (t + 3) - 1) ^ r := by
  induction r with
  | zero => simp [discreteTransferFrom]
  | succ r ih =>
    rw [Nat.succ_mul, discreteTransferFrom_concat, ih (by omega),
      background_transfer_one_period E t r (by omega), pow_succ']

/-- The exact transfer to every actual position of a background block: some
complete one-barrier periods, followed by a free incomplete period. -/
theorem background_transfer_block_prefix (E : ℝ) (t len : ℕ) (hlen : len ≤ blockLength t) :
    discreteTransferFrom backgroundSite E (blockStart t) len =
      discreteFree E ^ (len % period (t + 3)) *
        discreteCell E (barrierHeight (t + 3)) (period (t + 3) - 1) ^ (len / period (t + 3)) := by
  let q := period (t + 3)
  have hq : 0 < q := period_pos _
  have hr : len / q ≤ stepCount (t + 3) ^ 2 := by
    have hdiv : len / q ≤ blockLength t / q := Nat.div_le_div_right hlen
    rw [blockLength_eq_period_count, Nat.mul_div_cancel _ hq] at hdiv
    exact hdiv
  have hmod : len % q < q := Nat.mod_lt len hq
  have hdecomp : len = (len / q) * q + len % q := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod len q).symm
  have hfree : ∀ i, i < len % q →
      backgroundSite ((blockStart t + (len / q) * q) + i) = 0 := by
    intro i hi
    have hoff : (len / q) * q + i < blockLength t := by omega
    rw [Nat.add_assoc, backgroundSite_at_offset t _ hoff]
    have hmod' : ((len / q) * q + i + 1) % period (t + 3) = i + 1 := by
      change ((len / q) * q + i + 1) % q = i + 1
      have hiq : i + 1 < q := by omega
      simp [Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt hiq]
    rw [hmod']
    simp
  conv_lhs => rw [hdecomp]
  rw [discreteTransferFrom_concat,
    discreteTransferFrom_free_interval backgroundSite E _ (len % q) hfree,
    background_transfer_complete_periods E t (len / q) hr]

end ACInstability.Background
