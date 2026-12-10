/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.ContinuumMonodromy
public import ACInstability.Floquet.BlochAlgebra
public import ACInstability.Floquet.L2Cells
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Bounded genuine Bloch solutions on the positive half-line, including
discriminant band edges. The complex initial state is an actual eigenvector
of the genuine real period transfer; no diagonalization is required. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator NNReal
namespace ACInstability.Floquet

def continuumBlochState (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) (x : ℝ) : Fin 2→ℂ :=
  complexAction (periodicFlow q l E x) w

theorem continuumBlochState_zero (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) :
    continuumBlochState q l E w 0=w := by
  rw [continuumBlochState,periodicFlow,WholeLine.flow_zero,complexAction_one]

theorem continuumBlochState_continuousOn (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) :
    ContinuousOn (continuumBlochState q l E w) (Ici (0:ℝ)) := by
  have hT := WholeLine.flow_continuousOn (boundedContinuumPeriodicPotential q l) E 0
  have he (i j : Fin 2) : ContinuousOn
      (fun x : ℝ => (periodicFlow (𝕜:=ℝ) q l E x i j:ℂ)) (Ici 0) := by
    simpa only [Function.comp_def,periodicFlow] using
      Complex.continuous_ofReal.comp_continuousOn
        ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hT))
  apply continuousOn_pi.mpr
  intro i
  change ContinuousOn (fun x : ℝ => ∑ j : Fin 2,(periodicFlow (𝕜:=ℝ) q l E x i j:ℂ)*w j) (Ici 0)
  simp only [Fin.sum_univ_two]
  exact ((he i 0).mul_const (w 0)).add ((he i 1).mul_const (w 1))

theorem continuumBlochState_add_period (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (z : ℂ) (w : Fin 2→ℂ) (heigen : complexAction (continuumMonodromy q l E) w=z •w)
    (x : ℝ) (hx : 0≤x) :
    continuumBlochState q l E w (x+q)=z •continuumBlochState q l E w x := by
  have hm : algebraMonodromy q l E=continuumMonodromy q l E := rfl
  rw [continuumBlochState,periodicFlow_add_period q hq l E x hx,hm,
    complexAction_mul,heigen,complexAction_smul]
  rfl

theorem continuumBlochState_add_nat_period (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (z : ℂ) (w : Fin 2→ℂ) (heigen : complexAction (continuumMonodromy q l E) w=z •w)
    (x : ℝ) (hx : 0≤x) (n : ℕ) :
    continuumBlochState q l E w (x+(n:ℝ)*q)=z^n •continuumBlochState q l E w x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0≤x+(n:ℝ)*q := add_nonneg hx (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg q))
    rw [show x+((n+1:ℕ):ℝ)*q=(x+(n:ℝ)*q)+q by push_cast;ring,
      continuumBlochState_add_period q hq l E z w heigen _ hn,ih,smul_smul,pow_succ']

theorem continuumBlochState_add_nat_period_norm (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (z : ℂ) (hz : ‖z‖=1) (w : Fin 2→ℂ)
    (heigen : complexAction (continuumMonodromy q l E) w=z •w)
    (x : ℝ) (hx : 0≤x) (n : ℕ) :
    ‖continuumBlochState q l E w (x+(n:ℝ)*q)‖=‖continuumBlochState q l E w x‖ := by
  rw [continuumBlochState_add_nat_period q hq l E z w heigen x hx n,
    norm_smul,norm_pow,hz,one_pow,one_mul]

theorem continuumBlochState_bounded (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (z : ℂ) (hz : ‖z‖=1) (w : Fin 2→ℂ)
    (heigen : complexAction (continuumMonodromy q l E) w=z •w) :
    ∃ C : ℝ,0<C ∧ ∀ x : ℝ,0≤x → ‖continuumBlochState q l E w x‖≤C := by
  have hqR : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuumBlochState_continuousOn q l E w).mono (fun _ hx => hx.1) :
      ContinuousOn (continuumBlochState q l E w) (Icc (0:ℝ) q))
  refine ⟨|C|+1,by positivity,?_⟩
  intro x hx
  let n := Nat.floor (x/(q:ℝ))
  let t := x-(n:ℝ)*q
  have hnx : (n:ℝ)*q≤x :=
    (le_div_iff₀ hqR).mp (Nat.floor_le (div_nonneg hx hqR.le))
  have hxn : x<((n:ℝ)+1)*q :=
    (div_lt_iff₀ hqR).mp (Nat.lt_floor_add_one (x/(q:ℝ)))
  have ht0 : 0≤t := sub_nonneg.mpr hnx
  have htq : t≤q := by dsimp [t];nlinarith
  have hdecomp : x=t+(n:ℝ)*q := by dsimp [t];ring
  rw [hdecomp,continuumBlochState_add_nat_period_norm q hq l E z hz w heigen t ht0 n]
  exact (hC t ⟨ht0,htq⟩).trans (by linarith [le_abs_self C])

theorem continuum_bounded_bloch_state_of_band (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (hband : |continuumHalfTrace q l E|≤1) :
    ∃ (z : ℂ) (w : Fin 2→ℂ),‖z‖=1 ∧ w≠0 ∧
      complexAction (continuumMonodromy q l E) w=z •w ∧
      ∃ C : ℝ,0<C ∧ ∀ x : ℝ,0≤x → ‖continuumBlochState q l E w x‖≤C := by
  obtain ⟨z,w,hz,hw,heigen⟩ := unit_eigenstate_of_halfTrace_le
    (continuumMonodromy q l E) (continuumMonodromy_det q l E) hband
  exact ⟨z,w,hz,hw,heigen,continuumBlochState_bounded q hq l E z hz w heigen⟩
end ACInstability.Floquet
