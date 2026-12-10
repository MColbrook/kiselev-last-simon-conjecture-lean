/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.ContinuumBlochMass
public import ACInstability.Floquet.WeightedTransfer
public import ACInstability.Floquet.InhomogeneousObservability

/-! True integral equations, absolute continuity and positive scalar cell
mass for the actual continuum Bloch modes. These are the analytic inputs
used to construct genuine compactly supported whole-line Weyl packets. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator NNReal
namespace ACInstability.Floquet
open WholeLine

theorem flow_of_neg {𝕜 : Type*} [RCLike 𝕜] (V : BoundedRealPotential) (e : 𝕜)
    (a x : ℝ) (hx : x<0) : flow V e a x=1 := by
  unfold flow GeneralTransfer.algebraTransfer IntegralODE.halfLineSolution
  split_ifs with h
  · exact False.elim ((not_le_of_gt hx) h)
  · rfl

theorem continuumBlochState_of_neg (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ)
    (x : ℝ) (hx : x<0) : continuumBlochState q l E w x=w := by
  rw [continuumBlochState,periodicFlow,flow_of_neg _ _ _ _ hx,complexAction_one]

theorem weightedTransfer_periodic_eq (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) (x : ℝ) :
    weightedTransfer (forwardPotential (boundedContinuumPeriodicPotential q l) 0)
      (E:ℂ) w x=continuumBlochState q l E w x := by
  rw [weightedTransfer_eq_mulVec]
  by_cases hx : 0≤x
  · have hm := GeneralTransfer.map_algebraTransfer (Algebra.ofId ℝ ℂ)
      Complex.continuous_ofReal (forwardPotential (boundedContinuumPeriodicPotential q l) 0)
      E x hx
    change complexMatrix (periodicFlow (𝕜:=ℝ) q l E x)=
      GeneralTransfer.algebraTransfer
        (forwardPotential (boundedContinuumPeriodicPotential q l) 0) (E:ℂ) x at hm
    rw [← hm]
    rfl
  · have hn := lt_of_not_ge hx
    have hc : GeneralTransfer.algebraTransfer
        (forwardPotential (boundedContinuumPeriodicPotential q l) 0) (E:ℂ) x=1 :=
      flow_of_neg (boundedContinuumPeriodicPotential q l) (E:ℂ) 0 x hn
    rw [hc,Matrix.one_mulVec,continuumBlochState_of_neg q l E w x hn]

theorem continuumBlochState_entry_ac (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ)
    (R : ℝ) (hR : 0≤R) (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun x => continuumBlochState q l E w x i) 0 R := by
  have h := (weightedEntryCLM w i).lipschitzWith.comp_absolutelyContinuousOnInterval
    (GeneralTransfer.algebraTransfer_absolutelyContinuous
      (forwardPotential (boundedContinuumPeriodicPotential q l) 0) (E:ℂ) R hR)
  change AbsolutelyContinuousOnInterval
    (fun x => weightedTransfer (forwardPotential (boundedContinuumPeriodicPotential q l) 0)
      (E:ℂ) w x i) 0 R at h
  convert h using 1
  funext x
  exact (congrArg (fun v : Fin 2→ℂ => v i) (weightedTransfer_periodic_eq q l E w x)).symm

theorem continuumBlochState_integral_eq (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ)
    (t : ℝ) (ht : 0≤t) :
    (continuumBlochValue q l E w t=w 0+∫ s in 0..t,continuumBlochDerivative q l E w s) ∧
    (continuumBlochDerivative q l E w t=w 1+∫ s in 0..t,
      ((continuumPeriodicPotential q l s:ℂ)-(E:ℂ))*continuumBlochValue q l E w s) := by
  have hf := weightedTransfer_integral_eq
    (forwardPotential (boundedContinuumPeriodicPotential q l) 0) (E:ℂ) w t ht 0
  have hg := weightedTransfer_integral_eq
    (forwardPotential (boundedContinuumPeriodicPotential q l) 0) (E:ℂ) w t ht 1
  simp only [weightedTransfer_periodic_eq,ite_true] at hf
  have h10 : (1:Fin 2)≠0 := by decide
  simp only [weightedTransfer_periodic_eq,h10,ite_false] at hg
  refine ⟨hf,?_⟩
  simpa only [forwardPotential,boundedContinuumPeriodicPotential,zero_add,
    continuumBlochDerivative,continuumBlochValue] using hg

theorem continuumBlochState_hasDerivAt_ae (q : ℕ) (l E : ℝ) (w : Fin 2→ℂ) :
    ∀ᵐ x : ℝ ∂volume,0<x →
      HasDerivAt (continuumBlochValue q l E w) (continuumBlochDerivative q l E w x) x ∧
      HasDerivAt (continuumBlochDerivative q l E w)
        (((continuumPeriodicPotential q l x:ℂ)-(E:ℂ))*continuumBlochValue q l E w x) x := by
  let U := forwardPotential (boundedContinuumPeriodicPotential q l) 0
  have he (i : Fin 2) : ∀ᵐ x : ℝ ∂volume,0<x →
      HasDerivAt (fun t => continuumBlochState q l E w t i)
        (if i=0 then continuumBlochState q l E w x 1 else
          ((U x:ℂ)-(E:ℂ))*continuumBlochState q l E w x 0) x := by
    filter_upwards [GeneralTransfer.algebraTransfer_hasDerivAt_ae U (E:ℂ)] with x hx hxp
    have h := (weightedEntryCLM w i).hasFDerivAt.comp_hasDerivAt x (hx hxp)
    change HasDerivAt (fun t => weightedTransfer U (E:ℂ) w t i)
      (weightedEntryCLM w i
        (GeneralTransfer.generator (U x) (E:ℂ)*GeneralTransfer.algebraTransfer U (E:ℂ) x)) x at h
    have hfun : (fun t => continuumBlochState q l E w t i)=ᶠ[𝓝 x]
        (fun t => weightedTransfer U (E:ℂ) w t i) := by
      exact Eventually.of_forall (fun t =>
        (congrArg (fun v : Fin 2→ℂ => v i) (weightedTransfer_periodic_eq q l E w t)).symm)
    have hd := h.congr_of_eventuallyEq hfun
    rw [weightedEntry_generator] at hd
    have hval (j : Fin 2) : weightedEntryCLM w j (GeneralTransfer.algebraTransfer U (E:ℂ) x)=
        continuumBlochState q l E w x j :=
      congrArg (fun v : Fin 2→ℂ => v j) (weightedTransfer_periodic_eq q l E w x)
    rw [hval 0,hval 1] at hd
    exact hd
  filter_upwards [he 0,he 1] with x hf hg hx
  have h10 : (1:Fin 2)≠0 := by decide
  constructor
  · change HasDerivAt (fun t => continuumBlochState q l E w t 0)
      (continuumBlochState q l E w x 1) x
    simpa only [ite_true] using hf hx
  · change HasDerivAt (fun t => continuumBlochState q l E w t 1)
      (((continuumPeriodicPotential q l x:ℂ)-(E:ℂ))*continuumBlochState q l E w x 0) x
    simpa only [h10,ite_false,U,forwardPotential,boundedContinuumPeriodicPotential,zero_add] using hg hx
end ACInstability.Floquet
