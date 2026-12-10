/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.SubmissionDefinitions
public import ACInstability.Continuum.Green
public import ACInstability.Continuum.Forms

/-! The pure Mathlib-only Challenge graph is exactly the constructed
unbounded Dirichlet/Robin Schrödinger graph, including both weak derivatives
and the explicitly displayed exponential boundary trace. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap

namespace ACInstability.Submission
open ACInstability.Continuum

theorem inner_testToL2_half (u : HalfLineL2) (φ : HalfLineTest) :
    inner ℂ u (testToL2 φ)=∫ x, inner ℂ (u x) (φ x) ∂halfLineMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_testToL2 φ] with x hx
  rw [hx]

theorem palomarWeakDerivative_iff (u g : HalfLineL2) :
    Palomar.WeakDerivative u g ↔ HasWeakDerivative u g := by
  change (∀ φ : HalfLineTest,
    (∫ x, inner ℂ (u x) (deriv φ x) ∂halfLineMeasure)=
      -(∫ x, inner ℂ (g x) (φ x) ∂halfLineMeasure)) ↔ HasWeakDerivative u g
  simp only [HasWeakDerivative,inner_testToL2_half,testDerivative_apply]

theorem traceOf_eq_trace (u : sobolevH1) (g : HalfLineL2)
    (hg : HasWeakDerivative (u:HalfLineL2) g) :
    Palomar.traceOf (u:HalfLineL2) g=trace u := by
  have he : maximalDerivative u=g := (maximalDerivative_hasWeakDerivative u).unique hg
  rw [← he]
  change (∫ x, (Real.exp (-x):ℂ)*((u:HalfLineL2) x-(maximalDerivative u) x)
    ∂halfLineMeasure)=trace u
  rw [trace,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundaryLift_coeFn,Lp.coeFn_sub (u:HalfLineL2) (maximalDerivative u)]
    with x hφ hsub
  rw [hφ,hsub,Pi.sub_apply]
  simp only [realExponential,neg_one_mul,RCLike.inner_apply,Complex.conj_ofReal]
  exact mul_comm _ _

theorem traceOf_h2 (u : sobolevH2) :
    Palomar.traceOf (u:HalfLineL2) (h2FirstDerivative u:HalfLineL2)=traceH2 u :=
  traceOf_eq_trace (h2ToH1 u) _ (h2_hasWeakDerivative u)

theorem traceOf_h2_derivative (u : sobolevH2) :
    Palomar.traceOf (h2FirstDerivative u:HalfLineL2) (h2SecondDerivative u)=
      derivativeTrace u :=
  traceOf_eq_trace (h2FirstDerivative u) _ (h2_first_hasWeakDerivative u)

def continuumBoundary : Option ℝ → LeftBoundary
  | none => .dirichlet
  | some b => .robin b

def h2BoundaryCondition (β : Option ℝ) (u : sobolevH2) : Prop :=
  match β with
  | none => traceH2 u=0
  | some b => derivativeTrace u=(b:ℂ)*traceH2 u

theorem mem_schrodinger_option_iff_trace (V : BoundedRealPotential)
    (β : Option ℝ) (u : sobolevH2) :
    (u:HalfLineL2) ∈ (schrodinger (continuumBoundary β) V).domain ↔
      h2BoundaryCondition β u := by
  cases β with
  | none => exact mem_dirichletSchrodinger_iff_trace V u
  | some b => exact mem_robinSchrodinger_iff_trace b V u

theorem schrodingerGraph_of_H2 (V : BoundedRealPotential) (β : Option ℝ)
    (u : sobolevH2) (f : HalfLineL2) (hbc : h2BoundaryCondition β u)
    (heq : maximalExpression V u=f) :
    Palomar.schrodingerGraph (fun x => V x) β (u:HalfLineL2) f := by
  refine ⟨(h2FirstDerivative u:HalfLineL2),h2SecondDerivative u,
    (palomarWeakDerivative_iff _ _).mpr (h2_hasWeakDerivative u),
    (palomarWeakDerivative_iff _ _).mpr (h2_first_hasWeakDerivative u),?_,?_⟩
  · cases β <;> simpa only [h2BoundaryCondition,traceOf_h2,traceOf_h2_derivative] using hbc
  · rw [← heq]
    change (fun x => (-h2SecondDerivative u+V.operator u) x) =ᵐ[halfLineMeasure] _
    filter_upwards [Lp.coeFn_add (-h2SecondDerivative u) (V.operator u),
      Lp.coeFn_neg (h2SecondDerivative u),V.coeFn_operator (u:HalfLineL2)] with x hs hn hV
    rw [hs,Pi.add_apply,hn,Pi.neg_apply,hV]

theorem schrodingerGraph_to_H2 (V : BoundedRealPotential) (β : Option ℝ)
    (u f : HalfLineL2) (hgraph : Palomar.schrodingerGraph (fun x => V x) β u f) :
    ∃ U : sobolevH2, (U:HalfLineL2)=u ∧ h2BoundaryCondition β U ∧
      maximalExpression V U=f := by
  obtain ⟨g,h,hug,hgh,hbc,hae⟩ := hgraph
  have hug' := (palomarWeakDerivative_iff u g).mp hug
  have hgh' := (palomarWeakDerivative_iff g h).mp hgh
  have hu : u ∈ sobolevH2 := (mem_sobolevH2_iff u).mpr ⟨g,h,hug',hgh'⟩
  let U : sobolevH2 := ⟨u,hu⟩
  have hfirst : (h2FirstDerivative U:HalfLineL2)=g := (h2_hasWeakDerivative U).unique hug'
  have hgh'' : HasWeakDerivative (h2FirstDerivative U:HalfLineL2) h := by
    rw [hfirst]
    exact hgh'
  have hsecond : h2SecondDerivative U=h := (h2_first_hasWeakDerivative U).unique hgh''
  have htu : Palomar.traceOf u g=traceH2 U := traceOf_eq_trace (h2ToH1 U) g hug'
  have htg : Palomar.traceOf g h=derivativeTrace U := by
    rw [← hfirst]
    exact traceOf_eq_trace (h2FirstDerivative U) h hgh''
  refine ⟨U,rfl,?_,?_⟩
  · cases β <;> simpa only [h2BoundaryCondition,htu,htg] using hbc
  · have hf : f=V.operator u-h2SecondDerivative U := by
      apply Lp.ext
      filter_upwards [hae,Lp.coeFn_sub (V.operator u) (h2SecondDerivative U),
        V.coeFn_operator u] with x he hs hV
      rw [hs,Pi.sub_apply,hV,hsecond]
      exact he.trans (by ring)
    change -h2SecondDerivative U+V.operator u=f
    rw [hf]
    abel

/-- Exact graph equality, not merely an implication from the constructed
operator to the statement-side weak equation. -/
theorem schrodingerGraph_iff (V : BoundedRealPotential) (β : Option ℝ)
    (u f : HalfLineL2) :
    Palomar.schrodingerGraph (fun x => V x) β u f ↔
      ∃ hu : u ∈ (schrodinger (continuumBoundary β) V).domain,
        schrodinger (continuumBoundary β) V ⟨u,hu⟩=f := by
  constructor
  · intro h
    obtain ⟨U,he,hbc,hf⟩ := schrodingerGraph_to_H2 V β u f h
    obtain rfl := he
    have hdom := (mem_schrodinger_option_iff_trace V β U).mpr hbc
    refine ⟨hdom,?_⟩
    have hh := schrodinger_eq_maximalExpression (continuumBoundary β) V ⟨U,hdom⟩
    exact hh.trans hf
  · rintro ⟨hu,hf⟩
    let U := schrodingerToH2 (continuumBoundary β) V ⟨u,hu⟩
    apply schrodingerGraph_of_H2 V β U f
    · exact (mem_schrodinger_option_iff_trace V β U).mp hu
    · exact (schrodinger_eq_maximalExpression (continuumBoundary β) V ⟨u,hu⟩).symm.trans hf

theorem schrodinger_isSelfAdjointGraph (V : BoundedRealPotential) (β : Option ℝ) :
    Palomar.IsSelfAdjointGraph (Palomar.schrodingerGraph (fun x => V x) β) := by
  refine ⟨schrodinger (continuumBoundary β) V,
    (schrodinger_isSelfAdjoint (continuumBoundary β) V).dense_domain,
    schrodinger_isSelfAdjoint (continuumBoundary β) V,?_⟩
  intro u f
  exact schrodingerGraph_iff V β u f

end ACInstability.Submission
