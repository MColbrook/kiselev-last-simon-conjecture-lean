/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.WholeLineOperator
public import ACInstability.Submission.EssentialCertificates

/-! Exact two-way adapter between the Mathlib-only Challenge whole-line
weak differential graph and the constructed self-adjoint Schrödinger PMap.
This adapts the project's checked half-line Submission/ContinuumGraph proof
without an endpoint trace or boundary condition. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap
namespace ACInstability.Submission
open Floquet.WholeLine

theorem inner_testToL2_whole (u : WholeLineL2) (φ : WholeLineTest) :
    inner ℂ u (testToL2 φ)=∫ x,inner ℂ (u x) (φ x) ∂volume := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_testToL2 φ] with x hx
  rw [hx]

theorem palomarWholeWeakDerivative_iff (u g : WholeLineL2) :
    Palomar.WholeWeakDerivative u g ↔ HasWeakDerivative u g := by
  change (∀ φ : WholeLineTest,(∫ x,inner ℂ (u x) (deriv φ x) ∂volume)=
    -(∫ x,inner ℂ (g x) (φ x) ∂volume)) ↔ HasWeakDerivative u g
  simp only [HasWeakDerivative,inner_testToL2_whole,testDerivative_apply]

theorem palomarWholeSchrodingerGraph_iff (V : BoundedRealPotential) (u f : WholeLineL2) :
    Palomar.wholeSchrodingerGraph (fun x => V x) u f ↔ schrodingerGraph V u f := by
  constructor
  · rintro ⟨g,h,hug,hgh,hae⟩
    refine ⟨g,h,(palomarWholeWeakDerivative_iff u g).mp hug,
      (palomarWholeWeakDerivative_iff g h).mp hgh,?_⟩
    apply Lp.ext
    filter_upwards [hae,Lp.coeFn_add (-h) (V.operator u),Lp.coeFn_neg h,V.coeFn_operator u]
      with x hf hsum hn hV
    rw [hsum,Pi.add_apply,hn,Pi.neg_apply,hV]
    exact hf
  · rintro ⟨g,h,hug,hgh,rfl⟩
    refine ⟨g,h,(palomarWholeWeakDerivative_iff u g).mpr hug,
      (palomarWholeWeakDerivative_iff g h).mpr hgh,?_⟩
    filter_upwards [Lp.coeFn_add (-h) (V.operator u),Lp.coeFn_neg h,V.coeFn_operator u]
      with x hsum hn hV
    rw [hsum,Pi.add_apply,hn,Pi.neg_apply,hV]

theorem wholeSchrodingerGraph_actual (V : BoundedRealPotential) (u f : WholeLineL2) :
    Palomar.wholeSchrodingerGraph (fun x => V x) u f ↔
      ∃ hu : u∈(schrodinger V).domain,schrodinger V ⟨u,hu⟩=f := by
  rw [palomarWholeSchrodingerGraph_iff,schrodingerGraph_iff]

theorem wholeSchrodingerGraph_isSelfAdjoint (V : BoundedRealPotential) :
    Palomar.IsSelfAdjointGraph (Palomar.wholeSchrodingerGraph (fun x => V x)) := by
  refine ⟨schrodinger V,(schrodinger_selfAdjoint V).dense_domain,schrodinger_selfAdjoint V,?_⟩
  exact wholeSchrodingerGraph_actual V

theorem wholeSchrodingerGraph_spectralPoint_iff (V : BoundedRealPotential) (E : ℝ) :
    Palomar.IsRealSpectralPoint (Palomar.wholeSchrodingerGraph (fun x => V x)) E ↔
      (E:ℂ)∈Continuum.pmapSpectrum (schrodinger V) :=
  isRealSpectralPoint_iff_pmapSpectrum (schrodinger V)
    (Palomar.wholeSchrodingerGraph (fun x => V x)) (wholeSchrodingerGraph_actual V) E
end ACInstability.Submission
