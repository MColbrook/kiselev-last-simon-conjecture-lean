/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.ResolventCompact
public import ACInstability.Essential.Perturbation

/-! Essential-spectrum invariance for the actual half-line Schrödinger
operators under a bounded real decaying potential difference. The essential
spectrum here is the standard weak-null normalized Weyl-sequence notion. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 120000

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap NNReal

namespace ACInstability.Continuum

theorem schrodinger_domain_eq (boundary : LeftBoundary) (V U : BoundedRealPotential) :
    (schrodinger boundary V).domain=(schrodinger boundary U).domain := by
  have move (L M : BoundedRealPotential) (x : HalfLineL2)
      (hx : x ∈ (schrodinger boundary L).domain) :
      x ∈ (schrodinger boundary M).domain := by
    let u := schrodingerToH2 boundary L ⟨x,hx⟩
    cases boundary with
    | dirichlet =>
        apply (mem_dirichletSchrodinger_iff_trace M u).mpr
        exact (mem_dirichletSchrodinger_iff_trace L u).mp hx
    | robin b =>
        apply (mem_robinSchrodinger_iff_trace b M u).mpr
        exact (mem_robinSchrodinger_iff_trace b L u).mp hx
  apply Submodule.ext
  intro x
  exact ⟨move V U x,move U V x⟩

theorem potential_operator_eq_add (U V W : BoundedRealPotential)
    (hUV : ∀ x : ℝ, 0 < x → U x=V x+W x) :
    U.operator=V.operator+W.operator := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [U.coeFn_operator f,V.coeFn_operator f,W.coeFn_operator f,
    Lp.coeFn_add (V.operator f) (W.operator f),ae_restrict_mem measurableSet_Ioi]
    with x hU hV hW ha hx
  change U.operator f x=(V.operator f+W.operator f) x
  rw [hU,ha,Pi.add_apply,hV,hW,hUV x hx,Complex.ofReal_add,add_mul]

theorem schrodinger_sub_action_independent
    (boundary : LeftBoundary) (V U W : BoundedRealPotential)
    (hUV : ∀ x : ℝ, 0 < x → U x=V x+W x)
    (χ : HalfLineL2) (hχ : χ ∈ (schrodinger boundary V).domain)
    (hχU : χ ∈ (schrodinger boundary U).domain) :
    schrodinger boundary U ⟨χ,hχU⟩-
      schrodinger boundary V ⟨χ,hχ⟩=W.operator χ := by
  have he : schrodingerToH2 boundary U ⟨χ,hχU⟩=
      schrodingerToH2 boundary V ⟨χ,hχ⟩ := Subtype.ext rfl
  rw [schrodinger_eq_maximalExpression,schrodinger_eq_maximalExpression,he]
  change (-h2SecondDerivative (schrodingerToH2 boundary V ⟨χ,hχ⟩)+U.operator χ)-
    (-h2SecondDerivative (schrodingerToH2 boundary V ⟨χ,hχ⟩)+V.operator χ)=W.operator χ
  rw [potential_operator_eq_add U V W hUV,add_apply]
  abel

theorem schrodinger_sub_action (boundary : LeftBoundary) (V U W : BoundedRealPotential)
    (hUV : ∀ x : ℝ, 0 < x → U x=V x+W x)
    (χ : HalfLineL2) (hχ : χ ∈ (schrodinger boundary V).domain) :
    schrodinger boundary U ⟨χ,schrodinger_domain_eq boundary V U ▸ hχ⟩-
      schrodinger boundary V ⟨χ,hχ⟩=W.operator χ :=
  schrodinger_sub_action_independent boundary V U W hUV χ hχ
    (schrodinger_domain_eq boundary V U ▸ hχ)

theorem potential_resolvent_leftInverse
    (boundary : LeftBoundary) (V W : BoundedRealPotential)
    (C : CayleyRealization (schrodinger boundary V))
    (χ : HalfLineL2) (hχ : χ ∈ (schrodinger boundary V).domain) :
    W.operator (C.resolventOperator Complex.I (by simp)
      (schrodinger boundary V ⟨χ,hχ⟩-Complex.I • χ))=W.operator χ :=
  congrArg W.operator
    ((C.resolventOperator_isResolvent (schrodinger_isSelfAdjoint boundary V)
      Complex.I (by simp)).leftInverse ⟨χ,hχ⟩)

theorem schrodinger_relative_action
    (boundary : LeftBoundary) (V U W : BoundedRealPotential)
    (C : CayleyRealization (schrodinger boundary V))
    (hUV : ∀ x : ℝ, 0 < x → U x=V x+W x)
    (χ : HalfLineL2) (hχ : χ ∈ (schrodinger boundary V).domain) :
    schrodinger boundary U ⟨χ,schrodinger_domain_eq boundary V U ▸ hχ⟩-
      schrodinger boundary V ⟨χ,hχ⟩=
      (W.operator.comp (C.resolventOperator Complex.I (by simp)))
        (schrodinger boundary V ⟨χ,hχ⟩-Complex.I • χ) :=
  (schrodinger_sub_action boundary V U W hUV χ hχ).trans
    (potential_resolvent_leftInverse boundary V W C χ hχ).symm

/-- Specialization of the proved abstract Weyl theorem. Domain transport
stays inside the abstract operator proof; the concrete action uses
independent membership witnesses without reducing domain definitions. -/
theorem schrodinger_essSpectrum_eq_of_decaying_difference_with_realization
    (boundary : LeftBoundary) (V U W : BoundedRealPotential)
    (C : CayleyRealization (schrodinger boundary V))
    (hUV : ∀ x : ℝ, 0 < x → U x=V x+W x)
    (hW : Tendsto (fun x : ℝ => W x) atTop (nhds 0)) :
    Essential.essSpectrum (H := HalfLineL2) (A := schrodinger boundary V)
      (schrodinger_isSelfAdjoint boundary V)=
      Essential.essSpectrum (H := HalfLineL2) (A := schrodinger boundary U)
        (schrodinger_isSelfAdjoint boundary U) :=
  Essential.essSpectrum_eq_of_compact_multiplier_resolvent_of_action
    (H := HalfLineL2) (A := schrodinger boundary V) (B := schrodinger boundary U)
    (schrodinger_isSelfAdjoint boundary V) (schrodinger_isSelfAdjoint boundary U)
    (schrodinger_domain_eq boundary V U) W.operator C
    (C.perturbation_resolvent_isCompactOperator (boundary := boundary) (V := V) W hW _ _)
    (schrodinger_sub_action_independent boundary V U W hUV)

theorem schrodinger_essSpectrum_eq_of_decaying_difference
    (boundary : LeftBoundary) (V U W : BoundedRealPotential)
    (hUV : ∀ x : ℝ, 0 < x → U x=V x+W x)
    (hW : Tendsto (fun x : ℝ => W x) atTop (nhds 0)) :
    Essential.essSpectrum (H := HalfLineL2) (A := schrodinger boundary V)
      (schrodinger_isSelfAdjoint boundary V)=
      Essential.essSpectrum (H := HalfLineL2) (A := schrodinger boundary U)
        (schrodinger_isSelfAdjoint boundary U) :=
  schrodinger_essSpectrum_eq_of_decaying_difference_with_realization
    boundary V U W (cayleyRealization (schrodinger_isSelfAdjoint boundary V)) hUV hW

def potentialDifference (U V : BoundedRealPotential) : BoundedRealPotential where
  toFun x := U x-V x
  measurable := U.measurable.sub V.measurable
  bound := U.bound+V.bound
  abs_le x hx := by
    have hh := norm_sub_le (U x) (V x)
    simp only [Real.norm_eq_abs] at hh
    exact hh.trans (add_le_add (U.abs_le x hx) (V.abs_le x hx))

/-- Any two bounded real decaying half-line potentials have the same actual
essential spectrum for each fixed self-adjoint left endpoint condition. -/
theorem schrodinger_essSpectrum_eq_of_both_decay
    (boundary : LeftBoundary) (V U : BoundedRealPotential)
    (hV : Tendsto (fun x : ℝ => V x) atTop (nhds 0))
    (hU : Tendsto (fun x : ℝ => U x) atTop (nhds 0)) :
    Essential.essSpectrum (H := HalfLineL2) (A := schrodinger boundary V)
      (schrodinger_isSelfAdjoint boundary V)=
      Essential.essSpectrum (H := HalfLineL2) (A := schrodinger boundary U)
        (schrodinger_isSelfAdjoint boundary U) := by
  apply schrodinger_essSpectrum_eq_of_decaying_difference boundary V U (potentialDifference U V)
  · intro x _
    change U x=V x+(U x-V x)
    ring
  · simpa only [potentialDifference,sub_zero] using hU.sub hV

end ACInstability.Continuum
