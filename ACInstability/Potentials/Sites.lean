module

public import ACInstability.Potentials.Blocks

/-! Actual zero-based unit-site potentials. A site `n` represents the unit
interval `[n,n+1)` in the continuum and the lattice site `n+1` in the paper. -/

public section
noncomputable section

open Filter

namespace ACInstability

/-- The perturbation step containing unit site `n`. -/
@[expose] def stepIndex (n : ℕ) : ℕ := blockOffset n / stepLength (blockIndex n + 3)

/-- The background value on `[n,n+1)`: a barrier at the last site of each period. -/
@[expose] def backgroundSite (n : ℕ) : ℝ :=
  if (blockOffset n + 1) % period (blockIndex n + 3) = 0
  then barrierHeight (blockIndex n + 3) else 0

/-- The actual monotone step perturbation on `[n,n+1)`. -/
@[expose] def perturbationSite (n : ℕ) : ℝ :=
  ((stepCount (blockIndex n + 3) - stepIndex n : ℕ) : ℝ) *
    stepDrop (blockIndex n + 3)

theorem stepIndex_lt (n : ℕ) : stepIndex n < stepCount (blockIndex n + 3) := by
  unfold stepIndex
  apply (Nat.div_lt_iff_lt_mul (stepLength_pos _)).2
  exact blockOffset_lt n

theorem backgroundSite_nonneg (n : ℕ) : 0 ≤ backgroundSite n := by
  unfold backgroundSite
  split
  · exact (barrierHeight_pos _).le
  · rfl

theorem backgroundSite_le_barrier (n : ℕ) :
    backgroundSite n ≤ barrierHeight (blockIndex n + 3) := by
  unfold backgroundSite
  split
  · rfl
  · exact (barrierHeight_pos _).le

theorem perturbationSite_nonneg (n : ℕ) : 0 ≤ perturbationSite n :=
  (step_value_bounds (blockIndex n + 3) (stepIndex n)).1

theorem perturbationSite_le_height (n : ℕ) :
    perturbationSite n ≤ height (blockIndex n + 3) :=
  (step_value_bounds (blockIndex n + 3) (stepIndex n)).2

theorem stepDrop_le_perturbationSite (n : ℕ) :
    stepDrop (blockIndex n + 3) ≤ perturbationSite n := by
  have hs := stepIndex_lt n
  have hn : 1 ≤ stepCount (blockIndex n + 3) - stepIndex n := by omega
  have hr : (1 : ℝ) ≤ (stepCount (blockIndex n + 3) - stepIndex n : ℕ) := by
    exact_mod_cast hn
  simpa [perturbationSite] using
    mul_le_mul_of_nonneg_right hr (stepDrop_nonneg (blockIndex n + 3))

theorem stepDrop_le_height (j : ℕ) : stepDrop j ≤ height j := by
  rw [← stepCount_mul_stepDrop]
  have hm : (1 : ℝ) ≤ stepCount j := by exact_mod_cast stepCount_pos j
  simpa using mul_le_mul_of_nonneg_right hm (stepDrop_nonneg j)

theorem shifted_height_antitone : Antitone (fun t : ℕ => height (t + 3)) := by
  apply antitone_nat_of_succ_le
  intro t
  have h := (next_height_le_stepDrop (t + 3) (by omega)).trans (stepDrop_le_height (t + 3))
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem barrierHeight_antitone : Antitone barrierHeight := by
  intro j k hjk
  unfold barrierHeight
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hjk)

theorem backgroundSite_le_eighth (n : ℕ) : backgroundSite n ≤ 1 / 8 := by
  calc
    _ ≤ barrierHeight (blockIndex n + 3) := backgroundSite_le_barrier n
    _ ≤ barrierHeight 3 := barrierHeight_antitone (by omega)
    _ = _ := by norm_num [barrierHeight]

theorem perturbationSite_le_first_height (n : ℕ) : perturbationSite n ≤ height 3 := by
  exact (perturbationSite_le_height n).trans (shifted_height_antitone (Nat.zero_le _))

theorem perturbationSite_antitone : Antitone perturbationSite := by
  intro n m hnm
  have hblocks := blockIndex_monotone hnm
  rcases eq_or_lt_of_le hblocks with heq | hlt
  · have hoff : blockOffset n ≤ blockOffset m := by
      unfold blockOffset
      rw [heq]
      exact Nat.sub_le_sub_right hnm _
    have hsteps : stepIndex n ≤ stepIndex m := by
      unfold stepIndex
      rw [heq]
      exact Nat.div_le_div_right hoff
    have hsub : stepCount (blockIndex m + 3) - stepIndex m ≤
        stepCount (blockIndex n + 3) - stepIndex n := by rw [heq]; omega
    have hreal : ((stepCount (blockIndex m + 3) - stepIndex m : ℕ) : ℝ) ≤
        ((stepCount (blockIndex n + 3) - stepIndex n : ℕ) : ℝ) := by exact_mod_cast hsub
    unfold perturbationSite
    rw [heq]
    rw [heq] at hreal
    exact mul_le_mul_of_nonneg_right hreal (stepDrop_nonneg _)
  · calc
      perturbationSite m ≤ height (blockIndex m + 3) := perturbationSite_le_height m
      _ ≤ height ((blockIndex n + 1) + 3) :=
        shifted_height_antitone (Nat.succ_le_iff.mpr hlt)
      _ = height ((blockIndex n + 3) + 1) := by congr 1
      _ ≤ stepDrop (blockIndex n + 3) := next_height_le_stepDrop _ (by omega)
      _ ≤ perturbationSite n := stepDrop_le_perturbationSite n

theorem backgroundSite_at_offset (t r : ℕ) (hr : r < blockLength t) :
    backgroundSite (blockStart t + r) =
      if (r + 1) % period (t + 3) = 0 then barrierHeight (t + 3) else 0 := by
  simp [backgroundSite, blockIndex_add_offset t r hr, blockOffset_add t r hr]

theorem perturbationSite_at_offset (t r : ℕ) (hr : r < blockLength t) :
    perturbationSite (blockStart t + r) =
      ((stepCount (t + 3) - r / stepLength (t + 3) : ℕ) : ℝ) * stepDrop (t + 3) := by
  simp [perturbationSite, stepIndex, blockIndex_add_offset t r hr, blockOffset_add t r hr]

theorem perturbationSite_at_start (t : ℕ) : perturbationSite (blockStart t) = height (t + 3) := by
  simpa [stepCount_mul_stepDrop] using perturbationSite_at_offset t 0 (blockLength_pos t)

theorem backgroundSite_tendsto_zero : Tendsto backgroundSite atTop (nhds 0) := by
  have hj : Tendsto (fun n : ℕ => blockIndex n + 3) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (blockIndex n) 3) blockIndex_tendsto_atTop
  exact squeeze_zero backgroundSite_nonneg backgroundSite_le_barrier
    (barrierHeight_tendsto_zero.comp hj)

theorem perturbationSite_tendsto_zero : Tendsto perturbationSite atTop (nhds 0) := by
  have hj : Tendsto (fun n : ℕ => blockIndex n + 3) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (blockIndex n) 3) blockIndex_tendsto_atTop
  exact squeeze_zero perturbationSite_nonneg perturbationSite_le_height
    (height_tendsto_zero.comp hj)

end ACInstability
