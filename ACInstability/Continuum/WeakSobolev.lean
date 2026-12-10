/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.Dirichlet
public import Mathlib.Tactic.Ring

/-!
# Standard weak Sobolev meaning of the concrete realization

The maximal derivative is characterized in both directions by the usual
distribution pairing on compactly supported smooth half-line tests. The
second Sobolev domain therefore consists exactly of vectors with two weak
`L²` derivatives, and the constructed Dirichlet Laplacian acts as `-u''`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace LinearPMap Distributions ContDiff

namespace ACInstability.Continuum

/-- Exact equivalence between the adjoint construction and the distributional
weak derivative, including its value and domain. -/
theorem hasWeakDerivative_iff (u g : HalfLineL2) :
    HasWeakDerivative u g ↔ ∃ hu : u ∈ maximalDerivative.domain,
      maximalDerivative ⟨u,hu⟩ = g := by
  constructor
  · intro hweak
    have hpair : ∀ χ : testDerivativePMap.domain,
        ⟪u,testDerivativePMap χ⟫_ℂ = ⟪-g,(χ : HalfLineL2)⟫_ℂ := by
      intro χ
      obtain ⟨φ,hφ⟩ := χ.2
      have he : χ = ⟨testToL2 φ,testToL2_mem_testDerivative_domain φ⟩ :=
        Subtype.ext hφ.symm
      rw [he, testDerivativePMap_apply, inner_neg_left]
      exact hweak φ
    have huT : u ∈ testDerivativePMap†.domain :=
      (mem_adjoint_domain_iff_exists testDerivativePMap_dense u).mpr ⟨-g,hpair⟩
    have heT : testDerivativePMap† ⟨u,huT⟩ = -g :=
      adjoint_apply_eq_of_forall_inner testDerivativePMap_dense huT hpair
    have hu : u ∈ maximalDerivative.domain := by
      change u ∈ dirichletDerivative†.domain
      rw [dirichletDerivative_adjoint_eq]
      exact huT
    refine ⟨hu, ?_⟩
    have he : maximalDerivative ⟨u,hu⟩ = -testDerivativePMap† ⟨u,huT⟩ :=
      (LinearPMap.ext_iff.mp maximalDerivative_eq).2 (x := u) (hf := hu) (hg := huT)
    rw [he,heT,neg_neg]
  · rintro ⟨hu,rfl⟩
    exact maximalDerivative_hasWeakDerivative ⟨u,hu⟩

/-- Weak `L²` derivatives are unique as actual almost-everywhere classes. -/
theorem HasWeakDerivative.unique {u g h : HalfLineL2}
    (hg : HasWeakDerivative u g) (hh : HasWeakDerivative u h) : g = h := by
  obtain ⟨hu,he⟩ := (hasWeakDerivative_iff u g).mp hg
  obtain ⟨hu',he'⟩ := (hasWeakDerivative_iff u h).mp hh
  exact he.symm.trans he'

theorem HasWeakDerivative.add {u v g h : HalfLineL2}
    (hu : HasWeakDerivative u g) (hv : HasWeakDerivative v h) :
    HasWeakDerivative (u+v) (g+h) := by
  intro φ
  rw [inner_add_left, inner_add_left, hu φ, hv φ, neg_add]

theorem HasWeakDerivative.smul {u g : HalfLineL2}
    (hu : HasWeakDerivative u g) (a : ℂ) : HasWeakDerivative (a • u) (a • g) := by
  intro φ
  rw [inner_smul_left, inner_smul_left, hu φ, mul_neg]

theorem HasWeakDerivative.sub {u v g h : HalfLineL2}
    (hu : HasWeakDerivative u g) (hv : HasWeakDerivative v h) :
    HasWeakDerivative (u-v) (g-h) := by
  intro φ
  rw [inner_sub_left, inner_sub_left, hu φ, hv φ]
  ring

/-- The first Sobolev space has precisely its ordinary weak-derivative meaning. -/
theorem mem_sobolevH1_iff (u : HalfLineL2) :
    u ∈ sobolevH1 ↔ ∃ g : HalfLineL2, HasWeakDerivative u g := by
  constructor
  · intro hu
    exact ⟨maximalDerivative ⟨u,hu⟩,maximalDerivative_hasWeakDerivative ⟨u,hu⟩⟩
  · rintro ⟨g,hg⟩
    exact ((hasWeakDerivative_iff u g).mp hg).1

/-- The second Sobolev space is exactly the space of two successive square-integrable
distributional weak derivatives on the open half-line. -/
theorem mem_sobolevH2_iff (u : HalfLineL2) :
    u ∈ sobolevH2 ↔ ∃ g h : HalfLineL2,
      HasWeakDerivative u g ∧ HasWeakDerivative g h := by
  change u ∈ (pmapMul maximalDerivative maximalDerivative).domain ↔ _
  rw [mem_domain_pmapMul_iff]
  constructor
  · rintro ⟨hu,hg⟩
    exact ⟨maximalDerivative ⟨u,hu⟩,
      maximalDerivative ⟨maximalDerivative ⟨u,hu⟩,hg⟩,
      maximalDerivative_hasWeakDerivative ⟨u,hu⟩,
      maximalDerivative_hasWeakDerivative ⟨maximalDerivative ⟨u,hu⟩,hg⟩⟩
  · rintro ⟨g,h,hug,hgh⟩
    obtain ⟨hu,he⟩ := (hasWeakDerivative_iff u g).mp hug
    obtain ⟨hg,-⟩ := (hasWeakDerivative_iff g h).mp hgh
    exact ⟨hu,he.symm ▸ hg⟩

/-- The free Dirichlet operator acts by the negative second weak derivative.
Its domain restriction is the already-proved `H² ∩ H¹_0`, so this identifies
the actual differential expression, rather than only naming an operator. -/
theorem dirichletLaplacian_action (u : dirichletLaplacian.domain) :
    ∃ g h : HalfLineL2, HasWeakDerivative u g ∧ HasWeakDerivative g h ∧
      dirichletLaplacian u = -h := by
  obtain ⟨hD,hg⟩ := (mem_domain_pmapMul_iff
    (dirichletDerivative†) dirichletDerivative (u : HalfLineL2)).mp u.2
  let g : HalfLineL2 := dirichletDerivative ⟨u,hD⟩
  have hgM : g ∈ maximalDerivative.domain := hg
  let h : HalfLineL2 := maximalDerivative ⟨g,hgM⟩
  have hUM : (u : HalfLineL2) ∈ maximalDerivative.domain :=
    dirichletDerivative_le_maximal.1 hD
  have he : maximalDerivative ⟨u,hUM⟩ = g :=
    (dirichletDerivative_le_maximal.2 (x := ⟨u,hD⟩) (y := ⟨u,hUM⟩) rfl).symm
  refine ⟨g,h,he ▸ maximalDerivative_hasWeakDerivative ⟨u,hUM⟩,
    maximalDerivative_hasWeakDerivative ⟨g,hgM⟩, ?_⟩
  change dirichletLaplacian u = -(-dirichletDerivative† ⟨g,hg⟩)
  rw [neg_neg]
  exact pmapMul_apply (dirichletDerivative†) dirichletDerivative u hg

end ACInstability.Continuum
