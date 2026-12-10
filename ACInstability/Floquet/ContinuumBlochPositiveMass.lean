/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.ContinuumBlochRegularity

/-! Every nonzero genuine initial state has strictly positive scalar
L² mass in one period. The proof uses the checked actual integral state
equations and unit-interval observation, including all real energies. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator NNReal
namespace ACInstability.Floquet

theorem continuumBlochCellMass_pos (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (w : Fin 2→ℂ) (hw : w≠0) : 0<continuumBlochCellMass q l E w := by
  let F := continuumBlochValue q l E w
  let G := continuumBlochDerivative q l E w
  let K : ℝ→ℂ := fun s => ((continuumPeriodicPotential q l s:ℂ)-(E:ℂ))*F s
  let M := |l|+|E|
  have hM : 0≤M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hFc : ContinuousOn F (Icc (0:ℝ) 1) :=
    (continuumBlochValue_continuousOn q l E w).mono (fun _ hx => hx.1)
  have hGc : ContinuousOn G (Icc (0:ℝ) 1) :=
    (continuumBlochDerivative_continuousOn q l E w).mono (fun _ hx => hx.1)
  have hF0 : F 0=w 0 := congrArg (fun v : Fin 2→ℂ => v 0) (continuumBlochState_zero q l E w)
  have hG0 : G 0=w 1 := congrArg (fun v : Fin 2→ℂ => v 1) (continuumBlochState_zero q l E w)
  have hF (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : F t=F 0+∫ s in 0..t,G s := by
    rw [hF0]
    exact (continuumBlochState_integral_eq q l E w t ht.1).1
  have hG (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : G t=G 0+∫ s in 0..t,K s := by
    rw [hG0]
    exact (continuumBlochState_integral_eq q l E w t ht.1).2
  have hK : ∀ᵐ s : ℝ ∂volume,s∈Ioc (0:ℝ) 1 → ‖K s‖≤M*‖F s‖+0 := by
    exact Eventually.of_forall fun s _hs => by
      dsimp only [K]
      rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,add_zero]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (abs_sub _ _).trans
      change |continuumPeriodicPotential q l s|+|E|≤|l|+|E|
      exact add_le_add (continuumPeriodicPotential_abs_le q l s) le_rfl
  have hobs := forced_unit_interval_observability F G K (fun _ : ℝ => (0:ℝ)) M hM
    (fun _ => le_rfl) intervalIntegrable_const
    (by convert (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 1) using 1
        <;> norm_num) hFc hGc hF hG hK
  norm_num only [hF0,hG0] at hobs
  rw [intervalIntegral.integral_zero,add_zero] at hobs
  have hwpos : 0<‖w 0‖^2+‖w 1‖^2 := by
    by_cases h0 : w 0=0
    · have h1 : w 1≠0 := by
        intro h1
        apply hw
        ext i
        fin_cases i <;> simp [h0,h1]
      have hzero : (0:ℝ)^2=0 := by norm_num
      simpa only [h0,norm_zero,hzero,zero_add] using sq_pos_of_pos (norm_pos_iff.mpr h1)
    · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr h0),sq_nonneg ‖w 1‖]
  have hunit : 0<∫ s in (0:ℝ)..1,‖F s‖^2 := by
    by_contra hn
    have hnon : 0≤1024*(1+M)^2 := by positivity
    have hle : (∫ s in (0:ℝ)..1,‖F s‖^2)≤0 := le_of_not_gt hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hnon hle
    exact (not_le_of_gt hwpos) (hobs.trans hh)
  apply hunit.trans_le
  exact intervalIntegral.integral_mono_interval (le_rfl : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1)
    (by exact_mod_cast (show 1≤q by omega))
    (Eventually.of_forall (fun _ => sq_nonneg _))
    (continuumBlochValue_intervalIntegrable_sq q l E w 0 q le_rfl (Nat.cast_nonneg q))
end ACInstability.Floquet
