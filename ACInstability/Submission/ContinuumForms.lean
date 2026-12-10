/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Submission.ContinuumGraph

/-! The pure Challenge forms are the actual Dirichlet operator forms,
and the two nonnegative bounded potentials give exactly ε=1,c=0. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap NNReal

namespace ACInstability.Submission
open ACInstability.Continuum

def potentialSum (V W : BoundedRealPotential) : BoundedRealPotential where
  toFun x := V x+W x
  measurable := V.measurable.add W.measurable
  bound := V.bound+W.bound
  abs_le x hx := (abs_add_le (V x) (W x)).trans (add_le_add (V.abs_le x hx) (W.abs_le x hx))

theorem potential_energy_integrable (V : BoundedRealPotential) (u : HalfLineL2) :
    Integrable (fun x => V x*‖u x‖^2) halfLineMeasure := by
  have hi : Integrable (fun x => ‖u x‖^2) halfLineMeasure := (Lp.memLp u).norm.integrable_sq
  apply (hi.const_mul (V.bound:ℝ)).mono'
    (V.measurable.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [V.ae_abs_le] with x hx
  simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖u x‖)] using
    mul_le_mul_of_nonneg_right hx (sq_nonneg ‖u x‖)

theorem inner_operator_pairing (V : BoundedRealPotential) (u v : HalfLineL2) :
    inner ℂ u (V.operator v)=∫ x, (V x:ℂ)*inner ℂ (u x) (v x) ∂halfLineMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [V.coeFn_operator v] with x hx
  rw [hx]
  simpa only [smul_eq_mul] using inner_smul_right (u x) (v x) (V x:ℂ)

theorem dirichletDerivative_eq_of_weak (u : sobolevH10) (g : HalfLineL2)
    (hg : HasWeakDerivative (u:HalfLineL2) g) : dirichletDerivative u=g := by
  have h := (maximalDerivative_hasWeakDerivative ⟨u,sobolevH10_le_H1 u.2⟩).unique hg
  rwa [maximalDerivative_of_H10] at h

theorem representsDirichletForm (V : BoundedRealPotential) :
    Palomar.RepresentsDirichletForm (fun x => V x) := by
  intro u du v dv f hu hz hv hgraph
  have hu' := (palomarWeakDerivative_iff u du).mp hu
  have hv' := (palomarWeakDerivative_iff v dv).mp hv
  obtain ⟨hU,hDU⟩ := (hasWeakDerivative_iff u du).mp hu'
  let U : sobolevH1 := ⟨u,hU⟩
  have htr : trace U=0 := by
    rw [← traceOf_eq_trace U du hu']
    exact hz
  have hU0 : (u:HalfLineL2) ∈ sobolevH10 := (mem_H10_iff_trace_zero U).mpr htr
  let U0 : sobolevH10 := ⟨u,hU0⟩
  obtain ⟨hdom,hf⟩ := (schrodingerGraph_iff V none v f).mp hgraph
  change v ∈ (dirichletSchrodinger V).domain at hdom
  change dirichletSchrodinger V ⟨v,hdom⟩=f at hf
  have hh := inner_dirichletSchrodinger V U0 ⟨v,hdom⟩
  have hdu : dirichletDerivative U0=du := dirichletDerivative_eq_of_weak U0 du hu'
  have hdv : dirichletDerivative
      ⟨v,(mem_dirichletSchrodinger_domain_iff V v).mp hdom |>.1⟩=dv :=
    dirichletDerivative_eq_of_weak _ dv hv'
  rw [hf,hdu,hdv,inner_operator_pairing] at hh
  exact hh

theorem potential_energy_nonneg (V : BoundedRealPotential)
    (hV : ∀ x : ℝ, 0 < x → 0 ≤ V x) (u : HalfLineL2) :
    0 ≤ ∫ x, V x*‖u x‖^2 ∂halfLineMeasure := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (hV x hx) (sq_nonneg _)

theorem formComparison (V W : BoundedRealPotential)
    (hV : ∀ x : ℝ, 0 < x → 0 ≤ V x) (hW : ∀ x : ℝ, 0 < x → 0 ≤ W x) :
    Palomar.FormComparison (fun x => V x) (fun x => W x) := by
  refine ⟨representsDirichletForm V,representsDirichletForm (potentialSum V W),?_⟩
  intro u g _ _
  refine ⟨potential_energy_integrable V u,potential_energy_integrable (potentialSum V W) u,?_,?_⟩
  · exact le_add_of_nonneg_right (potential_energy_nonneg V hV u)
  · exact le_add_of_nonneg_right (potential_energy_nonneg (potentialSum V W)
      (fun x hx => add_nonneg (hV x hx) (hW x hx)) u)

end ACInstability.Submission
