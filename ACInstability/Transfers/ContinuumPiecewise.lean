/-
Copyright (c) 2026 Matthew J. Colbrook.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ACInstability.Transfers.ContinuumODE
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Piecewise
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
The actual fundamental matrix for a unit-cell potential `a (Nat.floor x)`.
Cell `n` is `[n,n+1)` and corresponds to paper site `n+1`. The solutions of
the differential equation are concatenated in increasing spatial order.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped Matrix Matrix.Norms.Operator Topology
open Set Filter MeasureTheory

namespace ACInstability.ContinuumTransfer

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Fundamental matrices at the integer endpoints, with the rightmost
matrix acting first on the initial column. -/
@[expose] def endpointTransfer (a : ℕ → 𝕜) (E : 𝕜) : ℕ → Mat 𝕜
  | 0 => 1
  | n+1 => constantTransfer (a n) E 1 * endpointTransfer a E n

@[simp] theorem endpointTransfer_zero (a : ℕ → 𝕜) (E : 𝕜) : endpointTransfer a E 0 = 1 := rfl

@[simp] theorem endpointTransfer_succ (a : ℕ → 𝕜) (E : 𝕜) (n : ℕ) :
    endpointTransfer a E (n+1) = constantTransfer (a n) E 1 * endpointTransfer a E n := rfl

/-- The concatenated actual fundamental solution. Assertions about the
half-line use `x ≥ 0`; this definition also gives a harmless extension to
negative `x` using the zeroth cell. -/
@[expose] def transfer (a : ℕ → 𝕜) (E : 𝕜) (x : ℝ) : Mat 𝕜 :=
  constantTransfer (a (Nat.floor x)) E (x - (Nat.floor x : ℝ)) *
    endpointTransfer a E (Nat.floor x)

@[simp] theorem transfer_nat (a : ℕ → 𝕜) (E : 𝕜) (n : ℕ) :
    transfer a E n = endpointTransfer a E n := by
  simp [transfer]

@[simp] theorem transfer_zero (a : ℕ → 𝕜) (E : 𝕜) : transfer a E 0 = 1 := by
  simpa using transfer_nat a E 0

theorem transfer_on_cell (a : ℕ → 𝕜) (E : 𝕜) (n : ℕ) (x : ℝ)
    (hx : x ∈ Ico (n : ℝ) (n+1)) :
    transfer a E x = constantTransfer (a n) E (x-n) * endpointTransfer a E n := by
  simp only [transfer, Nat.floor_eq_on_Ico n x hx]

/-- The same formula includes the right endpoint, because the next cell's
initial value is exactly the preceding cell's terminal value. -/
theorem transfer_on_closed_cell (a : ℕ → 𝕜) (E : 𝕜) (n : ℕ) (x : ℝ)
    (hx : x ∈ Icc (n : ℝ) (n+1)) :
    transfer a E x = constantTransfer (a n) E (x-n) * endpointTransfer a E n := by
  rcases lt_or_eq_of_le hx.2 with hlt | heq
  · exact transfer_on_cell a E n x ⟨hx.1, hlt⟩
  · subst x
    rw [show (n : ℝ)+1 = ((n+1 : ℕ) : ℝ) by simp, transfer_nat, endpointTransfer_succ]
    congr 2
    push_cast
    ring

theorem transfer_one_cell (a : ℕ → 𝕜) (E : 𝕜) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    transfer a E ((n:ℝ)+t) = constantTransfer (a n) E t * endpointTransfer a E n := by
  have h := transfer_on_closed_cell a E n ((n:ℝ)+t)
    (by constructor <;> linarith [ht.1, ht.2])
  simpa only [add_sub_cancel_left] using h

/-- The genuine Schrödinger first-order ODE at every interior cell point.
The countably many joining points need not have an ordinary derivative. -/
theorem transfer_hasDerivAt_on_cell (a : ℕ → 𝕜) (E : 𝕜) (n : ℕ) (x : ℝ)
    (hx : x ∈ Ioo (n : ℝ) (n+1)) :
    HasDerivAt (transfer a E) (generator (a n) E * transfer a E x) x := by
  have hc : HasDerivAt (fun y => constantTransfer (a n) E (y-n))
      (generator (a n) E * constantTransfer (a n) E (x-n)) x := by
    simpa only [Function.comp_def, one_smul, id_eq] using
      (constantTransfer_hasDerivAt (a n) E (x-n)).scomp x
        ((hasDerivAt_id x).sub_const (n:ℝ))
  have hm := hc.mul_const (endpointTransfer a E n)
  change HasDerivAt
    (fun y => constantTransfer (a n) E (y-n) * endpointTransfer a E n) _ x at hm
  have heq : transfer a E =ᶠ[𝓝 x]
      (fun y => constantTransfer (a n) E (y-n) * endpointTransfer a E n) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact transfer_on_cell a E n y ⟨hy.1.le, hy.2⟩
  have hval := transfer_on_cell a E n x ⟨hx.1.le, hx.2⟩
  have hder : HasDerivAt
      (fun y => constantTransfer (a n) E (y-n) * endpointTransfer a E n)
      (generator (a n) E * transfer a E x) x := by
    simpa only [mul_one, hval, mul_assoc] using hm
  exact hder.congr_of_eventuallyEq heq

theorem transfer_continuousOn_cell (a : ℕ → 𝕜) (E : 𝕜) (n : ℕ) :
    ContinuousOn (transfer a E) (Icc (n : ℝ) (n+1)) := by
  have hc : Continuous
      (fun x : ℝ => constantTransfer (a n) E (x-n) * endpointTransfer a E n) :=
    ((constantTransfer_continuous (a n) E).comp
      (continuous_id.sub continuous_const)).mul continuous_const
  exact hc.continuousOn.congr fun x hx => transfer_on_closed_cell a E n x hx

theorem transfer_continuousOn_endpointTransfer (a : ℕ → 𝕜) (E : 𝕜) (n : ℕ) :
    ContinuousOn (transfer a E) (Icc (0:ℝ) n) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, Icc_self] using
      continuousOn_singleton (transfer a E) (0:ℝ)
  | succ n ih =>
    have h := ih.union_of_isClosed (transfer_continuousOn_cell a E n)
      isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc (Nat.cast_nonneg n) (by linarith : (n:ℝ) ≤ n+1)] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h

/-- In particular there are no jumps at cell boundaries. -/
theorem transfer_continuousOn (a : ℕ → 𝕜) (E : 𝕜) :
    ContinuousOn (transfer a E) (Ici (0:ℝ)) := by
  intro x hx
  let n := Nat.floor x + 1
  have hxn : x < (n:ℝ) := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
  have hc := transfer_continuousOn_endpointTransfer a E n x ⟨hx, hxn.le⟩
  apply hc.congr_set
  filter_upwards [Iio_mem_nhds hxn] with y hy
  simp only [mem_Icc, mem_Ici]
  exact propext (and_iff_left hy.le)

/-- The first-order equation holds almost everywhere for Lebesgue measure
on the positive half-line, with the actual floor-lifted potential. -/
theorem transfer_hasDerivAt_ae (a : ℕ → 𝕜) (E : 𝕜) :
    ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))),
      HasDerivAt (transfer a E)
        (generator (a (Nat.floor x)) E * transfer a E x) x := by
  have hnot : ∀ᵐ x : ℝ ∂volume,
      x ∉ Set.range (fun n : ℕ => (n:ℝ)) :=
    (Set.countable_range (fun n : ℕ => (n:ℝ))).ae_notMem volume
  have hnot' := ae_restrict_of_ae (s := Ioi (0:ℝ)) hnot
  filter_upwards [hnot', ae_restrict_mem measurableSet_Ioi] with x hx hpos
  have hle : (Nat.floor x:ℝ) ≤ x := Nat.floor_le hpos.le
  have hne : (Nat.floor x:ℝ) ≠ x := fun heq => hx ⟨Nat.floor x, heq⟩
  exact transfer_hasDerivAt_on_cell a E (Nat.floor x) x
    ⟨lt_of_le_of_ne hle hne, Nat.lt_floor_add_one x⟩

end ACInstability.ContinuumTransfer
