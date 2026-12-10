/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.ContinuumPeriodFlow
public import Lean.Elab.Tactic.Omega

/-! Identification of the true measurable-coefficient flow with the literal
one-period square-barrier exponential product. All energies are covered. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator NNReal
namespace ACInstability.Floquet
open WholeLine

theorem continuumPeriodicPotential_free (q : ℕ) (l s : ℝ)
    (hs : 0≤s) (hsq : s<(q:ℝ)-1) : continuumPeriodicPotential q l s=0 := by
  have hf0 : (0:ℤ)≤Int.floor s := Int.floor_nonneg.mpr hs
  have hfl : Int.floor s<(q:ℤ)-1 := by
    have h := (Int.floor_le s).trans_lt hsq
    exact_mod_cast h
  have hmod : Int.floor s%(q:ℤ)=Int.floor s :=
    Int.emod_eq_of_lt hf0 (by omega)
  simp only [continuumPeriodicPotential,periodicBarrierSite,hmod]
  split_ifs with heq
  · exact False.elim ((ne_of_lt hfl) heq)
  · rfl

theorem continuumPeriodicPotential_barrier (q : ℕ) (hq : 1≤q) (l s : ℝ)
    (hs : (q:ℝ)-1≤s) (hsq : s<(q:ℝ)) : continuumPeriodicPotential q l s=l := by
  have hf : Int.floor s=(q:ℤ)-1 := Int.floor_eq_iff.mpr (by
    constructor <;> push_cast <;> linarith)
  have hmod : ((q:ℤ)-1)%(q:ℤ)=(q:ℤ)-1 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  simp [continuumPeriodicPotential,periodicBarrierSite,hf,hmod]

variable {𝕜 : Type*} [RCLike 𝕜]

def periodicFlow (q : ℕ) (l : ℝ) (e : 𝕜) (x : ℝ) : GeneralTransfer.Mat 𝕜 :=
  flow (boundedContinuumPeriodicPotential q l) e 0 x

def algebraMonodromy (q : ℕ) (l : ℝ) (e : 𝕜) : GeneralTransfer.Mat 𝕜 :=
  ContinuumTransfer.constantTransfer (algebraMap ℝ 𝕜 l) e 1*
    ContinuumTransfer.constantTransfer 0 e ((q:ℝ)-1)

theorem periodicFlow_one_period (q : ℕ) (hq : 2≤q) (l : ℝ) (e : 𝕜) :
    periodicFlow q l e q=algebraMonodromy q l e := by
  let V := boundedContinuumPeriodicPotential q l
  have hqR : (2:ℝ)≤q := by exact_mod_cast hq
  have hf : flow V e 0 ((q:ℝ)-1)=ContinuumTransfer.constantTransfer 0 e ((q:ℝ)-1) := by
    apply (flow_eq_constantTransfer V e 0 0 ((q:ℝ)-1) (by linarith) ?_).trans
      (by simp only [map_zero])
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (s:=Icc (0:ℝ) ((q:ℝ)-1))
        (show ∀ᵐ s : ℝ ∂volume,s≠(q:ℝ)-1 from by rw [ae_iff];simp)] with s hs hne
    change continuumPeriodicPotential q l (0+s)=0
    rw [zero_add]
    exact continuumPeriodicPotential_free q l s hs.1 (lt_of_le_of_ne hs.2 hne)
  have hb : flow V e ((q:ℝ)-1) 1=ContinuumTransfer.constantTransfer (algebraMap ℝ 𝕜 l) e 1 := by
    apply flow_eq_constantTransfer V e ((q:ℝ)-1) l 1 (by norm_num)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (s:=Icc (0:ℝ) 1)
        (show ∀ᵐ s : ℝ ∂volume,s≠1 from by rw [ae_iff];simp)] with s hs hne
    apply continuumPeriodicPotential_barrier q (by omega) l ((q:ℝ)-1+s)
    · linarith [hs.1]
    · linarith [lt_of_le_of_ne hs.2 hne]
  have h := flow_add V e 0 ((q:ℝ)-1) 1 (by linarith) (by norm_num)
  rw [show (q:ℝ)-1+1=q by ring,zero_add,hf,hb] at h
  exact h

theorem periodicFlow_shift_period (q : ℕ) (l : ℝ) (e : 𝕜) (a x : ℝ) (hx : 0≤x) :
    flow (boundedContinuumPeriodicPotential q l) e (a+q) x=
      flow (boundedContinuumPeriodicPotential q l) e a x := by
  apply flow_eq_of_potential_eq _ _ e (a+q) a x hx
  intro s _hs
  change continuumPeriodicPotential q l ((a+(q:ℝ))+s)=continuumPeriodicPotential q l (a+s)
  rw [show (a+(q:ℝ))+s=(a+s)+q by ring]
  exact continuumPeriodicPotential_periodic q l (a+s)

theorem periodicFlow_add_period (q : ℕ) (hq : 2≤q) (l : ℝ) (e : 𝕜)
    (x : ℝ) (hx : 0≤x) :
    periodicFlow q l e (x+q)=periodicFlow q l e x*algebraMonodromy q l e := by
  have h := flow_add (boundedContinuumPeriodicPotential q l) e 0 q x
    (Nat.cast_nonneg q) hx
  have hh : flow (boundedContinuumPeriodicPotential q l) e q x=
      flow (boundedContinuumPeriodicPotential q l) e 0 x := by
    simpa only [zero_add] using periodicFlow_shift_period q l e 0 x hx
  simp only [zero_add] at h
  rw [hh] at h
  change periodicFlow q l e ((q:ℝ)+x)=periodicFlow q l e x*periodicFlow q l e q at h
  rw [periodicFlow_one_period q hq] at h
  simpa only [add_comm (q:ℝ) x] using h

theorem periodicFlow_add_nat_period (q : ℕ) (hq : 2≤q) (l : ℝ) (e : 𝕜)
    (x : ℝ) (hx : 0≤x) (n : ℕ) :
    periodicFlow q l e (x+(n:ℝ)*q)=periodicFlow q l e x*algebraMonodromy q l e^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0≤x+(n:ℝ)*q := add_nonneg hx (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg q))
    rw [show x+((n+1:ℕ):ℝ)*q=(x+(n:ℝ)*q)+q by push_cast;ring,
      periodicFlow_add_period q hq l e _ hn,ih,pow_succ,mul_assoc]
end ACInstability.Floquet
