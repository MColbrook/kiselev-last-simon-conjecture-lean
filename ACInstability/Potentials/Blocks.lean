module

public import ACInstability.Construction
public import Mathlib.Data.Nat.Find
public import Lean.Elab.Tactic.Omega

/-! The actual consecutive spatial blocks of Section 4. The index `t` in this
module corresponds to the paper's index `j=t+3`, so `blockStart 0 = X₃ = 0`.
Every nonnegative integer site belongs to exactly one block. -/

public section

open scoped BigOperators
open Filter

namespace ACInstability

/-- The integer spatial length `m_j L_j` of block `j=t+3`. -/
@[expose] def blockLength (t : ℕ) : ℕ := stepCount (t + 3) * stepLength (t + 3)

/-- The left endpoint `X_(t+3)` of the actual consecutive block. -/
@[expose] def blockStart (t : ℕ) : ℕ := ∑ k ∈ Finset.range t, blockLength k

theorem blockLength_pos (t : ℕ) : 0 < blockLength t :=
  Nat.mul_pos (stepCount_pos _) (stepLength_pos _)

@[simp] theorem blockStart_zero : blockStart 0 = 0 := by simp [blockStart]

theorem blockStart_succ (t : ℕ) :
    blockStart (t + 1) = blockStart t + blockLength t := by
  simp [blockStart, Finset.sum_range_succ]

theorem blockStart_strictMono : StrictMono blockStart := by
  apply strictMono_nat_of_lt_succ
  intro t
  rw [blockStart_succ]
  exact Nat.lt_add_of_pos_right (blockLength_pos t)

theorem index_le_blockStart (t : ℕ) : t ≤ blockStart t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [blockStart_succ]
    have := blockLength_pos t
    omega

theorem exists_block_end (n : ℕ) : ∃ t : ℕ, n < blockStart (t + 1) :=
  ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (index_le_blockStart (n + 1))⟩

/-- The unique actual block containing the zero-based integer coordinate `n`. -/
@[expose] def blockIndex (n : ℕ) : ℕ := Nat.find (exists_block_end n)

theorem site_lt_block_end (n : ℕ) : n < blockStart (blockIndex n + 1) :=
  Nat.find_spec (exists_block_end n)

theorem block_start_le_site (n : ℕ) : blockStart (blockIndex n) ≤ n := by
  by_contra h
  have hn : n < blockStart (blockIndex n) := Nat.lt_of_not_ge h
  have hk : blockIndex n ≠ 0 := by
    intro hk
    simp [hk] at hn
  have hprev : n < blockStart (blockIndex n - 1 + 1) := by
    simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)] using hn
  have hminimal := Nat.find_min' (exists_block_end n) hprev
  change blockIndex n ≤ blockIndex n - 1 at hminimal
  omega

theorem blockStart_le_iff (t n : ℕ) : blockStart t ≤ n ↔ t ≤ blockIndex n := by
  constructor
  · intro h
    by_contra ht
    have hlt : blockIndex n < t := Nat.lt_of_not_ge ht
    have hmono : blockStart (blockIndex n + 1) ≤ blockStart t :=
      blockStart_strictMono.monotone (by omega)
    have hend := site_lt_block_end n
    omega
  · intro h
    exact (blockStart_strictMono.monotone h).trans (block_start_le_site n)

theorem blockIndex_monotone : Monotone blockIndex := by
  intro n m hnm
  exact (blockStart_le_iff (blockIndex n) m).mp ((block_start_le_site n).trans hnm)

theorem blockIndex_eq_of_bounds (n t : ℕ)
    (hlower : blockStart t ≤ n) (hupper : n < blockStart (t + 1)) :
    blockIndex n = t := by
  apply Nat.le_antisymm
  · exact Nat.find_min' (exists_block_end n) hupper
  · exact (blockStart_le_iff t n).mp hlower

theorem blockIndex_add_offset (t r : ℕ) (hr : r < blockLength t) :
    blockIndex (blockStart t + r) = t := by
  apply blockIndex_eq_of_bounds
  · omega
  · rw [blockStart_succ]
    omega

@[simp] theorem blockIndex_at_start (t : ℕ) : blockIndex (blockStart t) = t := by
  simpa using blockIndex_add_offset t 0 (blockLength_pos t)

/-- The integer position within its uniquely determined block. -/
@[expose] def blockOffset (n : ℕ) : ℕ := n - blockStart (blockIndex n)

theorem blockOffset_lt (n : ℕ) : blockOffset n < blockLength (blockIndex n) := by
  have hstart := block_start_le_site n
  have hend := site_lt_block_end n
  rw [blockStart_succ] at hend
  unfold blockOffset
  omega

@[simp] theorem blockOffset_add (t r : ℕ) (hr : r < blockLength t) :
    blockOffset (blockStart t + r) = r := by
  simp [blockOffset, blockIndex_add_offset t r hr]

theorem site_eq_start_add_offset (n : ℕ) :
    n = blockStart (blockIndex n) + blockOffset n := by
  have hstart := block_start_le_site n
  unfold blockOffset
  omega

theorem blockIndex_tendsto_atTop : Tendsto blockIndex atTop atTop := by
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [eventually_ge_atTop (blockStart t)] with n hn
  exact (blockStart_le_iff t n).mp hn

end ACInstability
