/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.ContinuumBlochAC
public import ACInstability.Floquet.ContinuumBlochPositiveMass

/-! Concrete true Bloch profile data used by compactly supported Weyl
packets. No spectral criterion or differential equation is assumed here. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator NNReal
namespace ACInstability.Floquet

theorem continuumBlochValue_integral_cell_indexed (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (z : ℂ) (hz : ‖z‖=1) (w : Fin 2→ℂ)
    (heigen : complexAction (continuumMonodromy q l E) w=z •w) (n : ℕ) :
    (∫ x in (n:ℝ)*q..((n+1:ℕ):ℝ)*q,‖continuumBlochValue q l E w x‖^2)=
      continuumBlochCellMass q l E w := by
  rw [show ((n+1:ℕ):ℝ)*q=(n:ℝ)*q+q by push_cast;ring]
  exact continuumBlochValue_integral_cell q hq l E z hz w heigen n

theorem continuumBlochValue_integral_core (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (z : ℂ) (hz : ‖z‖=1) (w : Fin 2→ℂ)
    (heigen : complexAction (continuumMonodromy q l E) w=z •w) (N : ℕ) :
    (∫ x in (q:ℝ)..((N+2:ℕ):ℝ)*q,‖continuumBlochValue q l E w x‖^2)=
      ((N:ℝ)+1)*continuumBlochCellMass q l E w := by
  have hN : 0≤((N+2:ℕ):ℝ)*q := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbig := continuumBlochValue_integral_periods q hq l E z hz w heigen (N+2)
  have hsmall : (∫ x in (0:ℝ)..q,‖continuumBlochValue q l E w x‖^2)=
      continuumBlochCellMass q l E w := rfl
  have hd := intervalIntegral.integral_interval_sub_left
    (continuumBlochValue_intervalIntegrable_sq q l E w 0 _ le_rfl hN)
    (continuumBlochValue_intervalIntegrable_sq q l E w 0 q le_rfl (Nat.cast_nonneg q))
  rw [← hd,hbig,hsmall]
  push_cast
  ring

theorem continuum_bloch_profile_data (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (hband : |continuumHalfTrace q l E|≤1) :
    ∃ (z : ℂ) (w : Fin 2→ℂ) (C : ℝ), ‖z‖=1 ∧ w≠0 ∧ 0<C ∧
      complexAction (continuumMonodromy q l E) w=z •w ∧
      0<continuumBlochCellMass q l E w ∧
      ∀ x : ℝ,0≤x → ‖continuumBlochValue q l E w x‖≤C ∧
        ‖continuumBlochDerivative q l E w x‖≤C := by
  obtain ⟨z,w,hz,hw,heigen,C,hC,hbound⟩ :=
    continuum_bounded_bloch_state_of_band q hq l E hband
  refine ⟨z,w,C,hz,hw,hC,heigen,continuumBlochCellMass_pos q hq l E w hw,?_⟩
  intro x hx
  exact ⟨(norm_le_pi_norm (continuumBlochState q l E w x) 0).trans (hbound x hx),
    (norm_le_pi_norm (continuumBlochState q l E w x) 1).trans (hbound x hx)⟩
end ACInstability.Floquet
