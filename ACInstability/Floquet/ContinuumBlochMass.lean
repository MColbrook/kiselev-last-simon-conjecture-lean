/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.ContinuumBloch

/-! Actual scalar Bloch values and their Lebesgue mass over repeated
periods. The identities concern the genuine differential-equation solution,
including the unit-modulus modes at both band edges. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator NNReal
namespace ACInstability.Floquet

def continuumBlochValue (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) (x : ℝ) : ℂ :=
  continuumBlochState q l E w x 0

def continuumBlochDerivative (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) (x : ℝ) : ℂ :=
  continuumBlochState q l E w x 1

theorem continuumBlochValue_continuousOn (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) :
    ContinuousOn (continuumBlochValue q l E w) (Ici (0:ℝ)) :=
  (continuous_apply 0).comp_continuousOn (continuumBlochState_continuousOn q l E w)

theorem continuumBlochDerivative_continuousOn (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) :
    ContinuousOn (continuumBlochDerivative q l E w) (Ici (0:ℝ)) :=
  (continuous_apply 1).comp_continuousOn (continuumBlochState_continuousOn q l E w)

theorem continuumBlochValue_intervalIntegrable_sq (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ)
    (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    IntervalIntegrable (fun x => ‖continuumBlochValue q l E w x‖^2) volume a b := by
  have hc : ContinuousOn (continuumBlochValue q l E w) (Icc a b) :=
    (continuumBlochValue_continuousOn q l E w).mono (fun _ hx => ha.trans hx.1)
  exact (hc.norm.pow 2).intervalIntegrable_of_Icc hab

theorem continuumBlochValue_add_nat_period_norm (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (z : ℂ) (hz : ‖z‖=1) (w : Fin 2→ℂ)
    (heigen : complexAction (continuumMonodromy q l E) w=z •w)
    (x : ℝ) (hx : 0≤x) (n : ℕ) :
    ‖continuumBlochValue q l E w (x+(n:ℝ)*q)‖=‖continuumBlochValue q l E w x‖ := by
  have h := congrArg (fun v : Fin 2→ℂ => v 0)
    (continuumBlochState_add_nat_period q hq l E z w heigen x hx n)
  change continuumBlochValue q l E w (x+(n:ℝ)*q)=z^n*continuumBlochValue q l E w x at h
  rw [h,norm_mul,norm_pow,hz,one_pow,one_mul]

def continuumBlochCellMass (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) : ℝ :=
  ∫ x in (0:ℝ)..q,‖continuumBlochValue q l E w x‖^2

theorem continuumBlochCellMass_nonneg (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) :
    0≤continuumBlochCellMass q l E w :=
  intervalIntegral.integral_nonneg (Nat.cast_nonneg q) (fun _ _ => sq_nonneg _)

theorem continuumBlochValue_integral_cell (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (z : ℂ) (hz : ‖z‖=1) (w : Fin 2→ℂ)
    (heigen : complexAction (continuumMonodromy q l E) w=z •w) (n : ℕ) :
    (∫ x in (n:ℝ)*q..(n:ℝ)*q+q,‖continuumBlochValue q l E w x‖^2)=
      continuumBlochCellMass q l E w := by
  have hi := intervalIntegral.integral_comp_add_left
    (fun x => ‖continuumBlochValue q l E w x‖^2) (a:=(0:ℝ)) (b:=(q:ℝ)) ((n:ℝ)*q)
  rw [add_zero] at hi
  rw [← hi]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx0 : 0≤x := (le_min le_rfl (Nat.cast_nonneg q)).trans hx.1
  change ‖continuumBlochValue q l E w ((n:ℝ)*q+x)‖^2=‖continuumBlochValue q l E w x‖^2
  rw [add_comm ((n:ℝ)*q) x,continuumBlochValue_add_nat_period_norm q hq l E z hz w heigen x hx0 n]

theorem continuumBlochValue_integral_periods (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (z : ℂ) (hz : ‖z‖=1) (w : Fin 2→ℂ)
    (heigen : complexAction (continuumMonodromy q l E) w=z •w) (N : ℕ) :
    (∫ x in (0:ℝ)..(N:ℝ)*q,‖continuumBlochValue q l E w x‖^2)=
      (N:ℝ)*continuumBlochCellMass q l E w := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN : 0≤(N:ℝ)*q := mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg q)
    have hstep : (N:ℝ)*q≤(N:ℝ)*q+q := le_add_of_nonneg_right (Nat.cast_nonneg q)
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (continuumBlochValue_intervalIntegrable_sq q l E w 0 ((N:ℝ)*q) le_rfl hN)
      (continuumBlochValue_intervalIntegrable_sq q l E w ((N:ℝ)*q) ((N:ℝ)*q+q) hN hstep)
    rw [show ((N+1:ℕ):ℝ)*q=(N:ℝ)*q+q by push_cast;ring,← hi,ih,
      continuumBlochValue_integral_cell q hq l E z hz w heigen N]
    push_cast
    ring
end ACInstability.Floquet
