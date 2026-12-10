/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Spectral.OperatorTransfer

/-! A commuting bounded operator preserves the genuine band ODE. If it
kills the initial state, uniqueness kills the propagated state. -/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set

namespace ACInstability.Spectral

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

theorem operator_kills_ode_of_commute (Q B : H →L[ℂ] H)
    (hQB : Q*B=B*Q) (v : ℕ → ℝ) (F G : ℝ → H)
    (hFc : ContinuousOn F (Ici (0:ℝ))) (hGc : ContinuousOn G (Ici (0:ℝ)))
    (hF : ∀ n : ℕ, ∀ s ∈ Ioo (n:ℝ) (n+1), HasDerivAt F (G s) s)
    (hG : ∀ n : ℕ, ∀ s ∈ Ioo (n:ℝ) (n+1),
      HasDerivAt G (v n • F s-B (F s)) s)
    (hQF : Q (F 0)=0) (hQG : Q (G 0)=0) (x : ℝ) (hx : 0 ≤ x) :
    Q (F x)=0 ∧ Q (G x)=0 := by
  have hcomm (u : H) : Q (B u)=B (Q u) :=
    congrArg (fun T : H →L[ℂ] H => T u) hQB
  have hF' (n : ℕ) (s : ℝ) (hs : s ∈ Ioo (n:ℝ) (n+1)) :
      HasDerivAt (fun t => Q (F t)) (Q (G s)) s := by
    simpa only [Function.comp_def,ContinuousLinearMap.coe_restrictScalars'] using
      (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hF n s hs)
  have hG' (n : ℕ) (s : ℝ) (hs : s ∈ Ioo (n:ℝ) (n+1)) :
      HasDerivAt (fun t => Q (G t)) (v n • Q (F s)-B (Q (F s))) s := by
    have hh := (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hG n s hs)
    simpa only [Function.comp_def,ContinuousLinearMap.coe_restrictScalars',map_sub,
      ContinuousLinearMap.map_smul_of_tower,hcomm] using hh
  have hh := pair_eq_operator_transfer v (B.restrictScalars ℝ) (fun t => Q (F t)) (fun t => Q (G t))
    (Q.continuous.comp_continuousOn hFc) (Q.continuous.comp_continuousOn hGc)
    hF' hG' x hx
  rw [hQF,hQG] at hh
  have hpair : ((0:H),(0:H))=(0:H×H) := rfl
  rw [hpair,map_zero] at hh
  exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

end ACInstability.Spectral
