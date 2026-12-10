/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.Robin

/-!
# Differential expressions of all fixed left endpoint realizations

The Robin factorization is identified with the negative second weak derivative.
Consequently every constructed fixed-boundary Hamiltonian acts by `-u''+Vu`
on the actual half-line `L²` space, with the Sobolev domains previously proved.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace LinearPMap

namespace ACInstability.Continuum

/-- The Robin factorization acts by `-u''`, not by a different Hamiltonian. -/
theorem robinLaplacian_action (b : ℝ) (u : (robinLaplacian b).domain) :
    ∃ f h : HalfLineL2, HasWeakDerivative u f ∧ HasWeakDerivative f h ∧
      robinLaplacian b u = -h := by
  have hp : (u : HalfLineL2) ∈ (adjointMulSelf (robinDerivative b)).domain := u.2.1
  obtain ⟨hu,hgadj⟩ := (mem_domain_pmapMul_iff
    ((robinDerivative b)†) (robinDerivative b) (u : HalfLineL2)).mp hp
  let f : HalfLineL2 := maximalDerivative ⟨u,hu⟩
  let g : HalfLineL2 := robinDerivative b ⟨u,hu⟩
  have hg : g ∈ sobolevH10 := (robinDerivative_adjoint_domain b) ▸ hgadj
  let g' : HalfLineL2 := dirichletDerivative ⟨g,hg⟩
  let h : HalfLineL2 := g' + (b : ℂ) • f
  have huf : HasWeakDerivative u f := maximalDerivative_hasWeakDerivative ⟨u,hu⟩
  have hgg' : HasWeakDerivative g g' := by
    have he : maximalDerivative ⟨g,sobolevH10_le_H1 hg⟩ = g' :=
      (dirichletDerivative_le_maximal.2 (x := ⟨g,hg⟩)
        (y := ⟨g,sobolevH10_le_H1 hg⟩) rfl).symm
    exact he ▸ maximalDerivative_hasWeakDerivative ⟨g,sobolevH10_le_H1 hg⟩
  have hgf : g + (b : ℂ) • (u : HalfLineL2) = f := by
    change (maximalDerivative ⟨u,hu⟩ - (b : ℂ) • (u : HalfLineL2)) +
      (b : ℂ) • (u : HalfLineL2) = _
    exact sub_add_cancel _ _
  have hfh : HasWeakDerivative f h := by
    have hw := hgg'.add (huf.smul (b : ℂ))
    rw [hgf] at hw
    exact hw
  have hadj : (robinDerivative b)† ⟨g,hgadj⟩ = -g' - (b : ℂ) • g := by
    have he := (LinearPMap.ext_iff.mp (robinDerivative_adjoint b)).2
      (x := g) (hf := hgadj) (hg := hg)
    simpa only [subSmul_apply,LinearPMap.neg_apply] using he
  have hprod : adjointMulSelf (robinDerivative b) ⟨u,hp⟩ =
      -g' - (b : ℂ) • g := by
    change pmapMul ((robinDerivative b)†) (robinDerivative b) ⟨u,hp⟩ = _
    rw [pmapMul_apply ((robinDerivative b)†) (robinDerivative b) ⟨u,hp⟩ hgadj]
    exact hadj
  refine ⟨f,h,huf,hfh, ?_⟩
  change adjointMulSelf (robinDerivative b) ⟨u,hp⟩ +
    (BoundedRealPotential.const (-(b^2))).operator u = -h
  rw [hprod,BoundedRealPotential.operator_const]
  have hgval : g = f - (b : ℂ) • (u : HalfLineL2) := rfl
  rw [hgval]
  change -g' - (b : ℂ) • (f - (b : ℂ) • (u : HalfLineL2)) +
    ((-(b^2) : ℝ) : ℂ) • (u : HalfLineL2) = -(g' + (b : ℂ) • f)
  simp only [Complex.ofReal_neg,Complex.ofReal_pow]
  module

/-- Every fixed left endpoint realization acts by the actual Schrödinger
expression `-u''+Vu`, with two genuine weak `L²` derivatives. -/
theorem schrodinger_action (boundary : LeftBoundary) (V : BoundedRealPotential)
    (u : (schrodinger boundary V).domain) :
    ∃ f h : HalfLineL2, HasWeakDerivative u f ∧ HasWeakDerivative f h ∧
      schrodinger boundary V u = -h + V.operator u := by
  cases boundary with
  | dirichlet =>
    have hu : (u : HalfLineL2) ∈ dirichletLaplacian.domain := u.2.1
    obtain ⟨f,h,huf,hfh,ha⟩ := dirichletLaplacian_action ⟨u,hu⟩
    refine ⟨f,h,huf,hfh, ?_⟩
    change dirichletLaplacian ⟨u,hu⟩ + V.operator u = _
    rw [ha]
  | robin b =>
    have hu : (u : HalfLineL2) ∈ (robinLaplacian b).domain := u.2.1
    obtain ⟨f,h,huf,hfh,ha⟩ := robinLaplacian_action b ⟨u,hu⟩
    refine ⟨f,h,huf,hfh, ?_⟩
    change robinLaplacian b ⟨u,hu⟩ + V.operator u = _
    rw [ha]

end ACInstability.Continuum
