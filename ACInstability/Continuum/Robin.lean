/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.ClosedAdjoint
public import ACInstability.Continuum.Forms
public import Mathlib.Tactic.Module

/-!
# Concrete Robin realizations at the regular left endpoint

For real `b`, put `D_b = ∂ - b` on `H¹(0,∞)`. This is a closed densely
defined actual weak differential operator. Its positive self-adjoint product
`D_b†D_b`, shifted by the bounded real constant `-b²`, is the free Robin
Laplacian. Its boundary condition is expressed intrinsically in Sobolev
classes as `u' - b u ∈ H¹_0`; for an `H²` representative this is the usual
Robin relation `u'(0)=b u(0)`. The definitions and operator-domain statements
below use the intrinsic Sobolev relation, without choosing pointwise traces.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped NNReal InnerProductSpace LinearPMap

namespace ACInstability.Continuum

/-- A real constant, as an actual measurable bounded potential. -/
def BoundedRealPotential.const (c : ℝ) : BoundedRealPotential where
  toFun := fun _ => c
  measurable := measurable_const
  bound := ⟨|c|,abs_nonneg c⟩
  abs_le := fun _ _ => le_rfl

theorem BoundedRealPotential.operator_const (c : ℝ) (u : HalfLineL2) :
    (BoundedRealPotential.const c).operator u = (c : ℂ) • u := by
  apply Lp.ext
  filter_upwards [(BoundedRealPotential.const c).coeFn_operator u,
    Lp.coeFn_smul (c : ℂ) u] with x hc hs
  rw [hc,hs]
  rfl

/-- The maximal weak derivative is densely defined because it contains the
dense minimal derivative domain. -/
theorem maximalDerivative_dense : HasDenseDomain maximalDerivative :=
  Dense.mono (SetLike.coe_subset_coe.mpr dirichletDerivative_le_maximal.1)
    dirichletDerivative_dense

/-- The maximal derivative's adjoint is the negative minimal derivative. -/
theorem maximalDerivative_adjoint : maximalDerivative† = -dirichletDerivative := by
  rw [maximalDerivative,
    adjoint_neg (hasDenseDomain_adjoint dirichletDerivative_dense dirichletDerivative_isClosed),
    adjoint_adjoint_eq_of_isClosed dirichletDerivative_dense dirichletDerivative_isClosed]

/-- The concrete first-order factor for a Robin condition with real parameter `b`. -/
def robinDerivative (b : ℝ) : HalfLineL2 →ₗ.[ℂ] HalfLineL2 :=
  subSmul maximalDerivative (b : ℂ)

theorem robinDerivative_dense (b : ℝ) : HasDenseDomain (robinDerivative b) :=
  maximalDerivative_dense

theorem robinDerivative_isClosed (b : ℝ) : (robinDerivative b).IsClosed :=
  isClosed_subSmul maximalDerivative_isClosed (b : ℂ)

/-- Adjoint of the actual Robin factor, including its zero-boundary domain. -/
theorem robinDerivative_adjoint (b : ℝ) :
    (robinDerivative b)† = subSmul (-dirichletDerivative) (b : ℂ) := by
  rw [robinDerivative,adjoint_subSmul maximalDerivative_dense,maximalDerivative_adjoint]
  simp

theorem robinDerivative_adjoint_domain (b : ℝ) :
    (robinDerivative b)†.domain = sobolevH10 := by
  rw [robinDerivative_adjoint]
  rfl

/-- The concrete free Robin Laplacian: `D_b†D_b - b²`, on its actual product domain. -/
def robinLaplacian (b : ℝ) : HalfLineL2 →ₗ.[ℂ] HalfLineL2 :=
  adjointMulSelf (robinDerivative b) +
    ((BoundedRealPotential.const (-(b^2))).operator :
      HalfLineL2 →ₗ[ℂ] HalfLineL2).toPMap ⊤

/-- Every real Robin parameter gives a genuine self-adjoint realization. -/
theorem robinLaplacian_isSelfAdjoint (b : ℝ) : IsSelfAdjoint (robinLaplacian b) :=
  isSelfAdjoint_add_of_isSelfAdjoint
    (isSelfAdjoint_adjointMulSelf (robinDerivative_dense b) (robinDerivative_isClosed b)).1
    (BoundedRealPotential.const (-(b^2))).operator_isSelfAdjoint

/-- The product's actual Sobolev boundary condition, with all domain qualifications explicit. -/
theorem mem_robinLaplacian_domain_iff (b : ℝ) (u : HalfLineL2) :
    u ∈ (robinLaplacian b).domain ↔ ∃ hu : u ∈ sobolevH1,
      maximalDerivative ⟨u,hu⟩ - (b : ℂ) • u ∈ sobolevH10 := by
  change u ∈ (adjointMulSelf (robinDerivative b)).domain ⊓ ⊤ ↔ _
  rw [inf_top_eq]
  change u ∈ (pmapMul ((robinDerivative b)†) (robinDerivative b)).domain ↔ _
  rw [mem_domain_pmapMul_iff]
  simp only [robinDerivative_adjoint_domain]
  rfl

/-- The Robin product domain consists of second Sobolev vectors satisfying
the intrinsic zero-trace relation `u' - b u ∈ H¹_0`. -/
theorem mem_robinLaplacian_domain_H2 (b : ℝ) (u : HalfLineL2) :
    u ∈ (robinLaplacian b).domain ↔ ∃ hu : u ∈ sobolevH1,
      u ∈ sobolevH2 ∧
        maximalDerivative ⟨u,hu⟩ - (b : ℂ) • u ∈ sobolevH10 := by
  rw [mem_robinLaplacian_domain_iff]
  constructor
  · rintro ⟨hu,hbc⟩
    have hdu : maximalDerivative ⟨u,hu⟩ ∈ sobolevH1 := by
      have h := sobolevH1.add_mem (sobolevH10_le_H1 hbc)
        (sobolevH1.smul_mem (b : ℂ) hu)
      simpa only [sub_add_cancel] using h
    refine ⟨hu, ?_,hbc⟩
    exact (mem_domain_pmapMul_iff maximalDerivative maximalDerivative u).mpr ⟨hu,hdu⟩
  · rintro ⟨hu,-,hbc⟩
    exact ⟨hu,hbc⟩

/-- The Robin Hamiltonian with a concrete bounded real multiplication potential. -/
def robinSchrodinger (b : ℝ) (V : BoundedRealPotential) : HalfLineL2 →ₗ.[ℂ] HalfLineL2 :=
  robinLaplacian b + (V.operator : HalfLineL2 →ₗ[ℂ] HalfLineL2).toPMap ⊤

theorem robinSchrodinger_isSelfAdjoint (b : ℝ) (V : BoundedRealPotential) :
    IsSelfAdjoint (robinSchrodinger b V) :=
  isSelfAdjoint_add_of_isSelfAdjoint (robinLaplacian_isSelfAdjoint b) V.operator_isSelfAdjoint

theorem mem_robinSchrodinger_domain_iff (b : ℝ) (V : BoundedRealPotential) (u : HalfLineL2) :
    u ∈ (robinSchrodinger b V).domain ↔ ∃ hu : u ∈ sobolevH1,
      u ∈ sobolevH2 ∧
        maximalDerivative ⟨u,hu⟩ - (b : ℂ) • u ∈ sobolevH10 := by
  change u ∈ (robinLaplacian b).domain ⊓ ⊤ ↔ _
  rw [inf_top_eq,mem_robinLaplacian_domain_H2]

/-- All separated self-adjoint left conditions at the regular endpoint:
Dirichlet, or a real Robin parameter in `u'(0)=b u(0)`. The operator domains
use the equivalent intrinsic Sobolev conditions stated above. -/
inductive LeftBoundary where
  | dirichlet
  | robin (b : ℝ)

/-- The actual half-line Schrödinger realization for each fixed left endpoint condition. -/
def schrodinger (boundary : LeftBoundary) (V : BoundedRealPotential) :
    HalfLineL2 →ₗ.[ℂ] HalfLineL2 :=
  match boundary with
  | .dirichlet => dirichletSchrodinger V
  | .robin b => robinSchrodinger b V

theorem schrodinger_isSelfAdjoint (boundary : LeftBoundary) (V : BoundedRealPotential) :
    IsSelfAdjoint (schrodinger boundary V) := by
  cases boundary with
  | dirichlet => exact dirichletSchrodinger_isSelfAdjoint V
  | robin b => exact robinSchrodinger_isSelfAdjoint b V

end ACInstability.Continuum
