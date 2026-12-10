/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Spectral.ContinuumWeylCells
public import ACInstability.Transfers.ContinuumCellODE

/-! The canonical state of the actual square-integrable Weyl solution is
exactly the genuine complex-energy transfer applied to its boundary state. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set
open scoped Matrix NNReal

namespace ACInstability.Spectral
open ACInstability.Continuum ACInstability.ContinuumTransfer

theorem continuumWeyl_transfer_state (V : BoundedRealPotential) (v : ℕ → ℝ)
    (hV : ∀ x : ℝ, 0 < x → V x=v (Nat.floor x))
    (z : ℂ) (hz : z.im ≠ 0) (n : ℕ) :
    endpointTransfer (fun k => (v k:ℂ)) z n *ᵥ ![1,weylM V z] =
      ![continuumWeylValue V z hz n,continuumWeylDerivative V z hz n] := by
  induction n with
  | zero => simp [endpointTransfer,continuumWeylValue_zero,continuumWeylDerivative_zero]
  | succ n ih =>
    obtain ⟨hFc,hGc,hode⟩ := continuumWeyl_cell_ode V v hV z hz n
    have hh := state_eq_constantTransfer_on_Icc (v n:ℂ) z
      (fun s => continuumWeylValue V z hz ((n:ℝ)+s))
      (fun s => continuumWeylDerivative V z hz ((n:ℝ)+s))
      0 1 hFc hGc (fun s hs => (hode s hs).1) (fun s hs => (hode s hs).2)
      1 ⟨by norm_num,le_rfl⟩
    rw [endpointTransfer,← Matrix.mulVec_mulVec,ih]
    simpa only [Nat.cast_add,Nat.cast_one,sub_zero,add_zero] using hh.symm

theorem continuumWeyl_transfer_state_at (V : BoundedRealPotential) (v : ℕ → ℝ)
    (hV : ∀ x : ℝ, 0 < x → V x=v (Nat.floor x))
    (z : ℂ) (hz : z.im ≠ 0) (x : ℝ) (hx : 0 ≤ x) :
    transfer (fun k => (v k:ℂ)) z x *ᵥ ![1,weylM V z] =
      ![continuumWeylValue V z hz x,continuumWeylDerivative V z hz x] := by
  let n := Nat.floor x
  obtain ⟨hFc,hGc,hode⟩ := continuumWeyl_cell_ode V v hV z hz n
  have hs : x-(n:ℝ) ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr (Nat.floor_le hx)
    · linarith [Nat.lt_floor_add_one x]
  have hh := state_eq_constantTransfer_on_Icc (v n:ℂ) z
    (fun s => continuumWeylValue V z hz ((n:ℝ)+s))
    (fun s => continuumWeylDerivative V z hz ((n:ℝ)+s))
    0 1 hFc hGc (fun s hs => (hode s hs).1) (fun s hs => (hode s hs).2)
    (x-n) hs
  rw [transfer,← Matrix.mulVec_mulVec,continuumWeyl_transfer_state V v hV z hz]
  simpa only [sub_zero,add_zero,add_sub_cancel] using hh.symm

end ACInstability.Spectral
