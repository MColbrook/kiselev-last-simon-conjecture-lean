/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.WeakSobolev

/-!
# Closed densely defined operators and their double adjoints

These are geometric Hilbert-space proofs using orthogonal decomposition of
the actual closed graph. They are used to identify the maximal derivative's
adjoint with the negative minimal derivative, and hence to construct all
Robin endpoint realizations without assuming an extension theorem.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap

namespace ACInstability.Continuum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint of a closed densely defined operator is densely defined. -/
theorem hasDenseDomain_adjoint {T : H →ₗ.[ℂ] H} (hT : HasDenseDomain T)
    (hcl : T.IsClosed) : HasDenseDomain (T†) := by
  apply dense_iff_orthogonal_eq_bot.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro y hy
  let e : WithLp 2 (H × H) →ₗ[ℂ] H × H :=
    (WithLp.linearEquiv 2 ℂ (H × H)).toLinearMap
  let G : Submodule ℂ (WithLp 2 (H × H)) := T.graph.comap e
  have hG : _root_.IsClosed (G : Set (WithLp 2 (H × H))) :=
    hcl.preimage (WithLp.prod_continuous_ofLp 2 H H)
  obtain ⟨⟨g,k⟩,⟨hg,hk,hsum⟩,-⟩ :=
    existsUnique_add_mem_orthogonal hG (WithLp.toLp 2 (0,y))
  have hg' : ((WithLp.ofLp g).1,(WithLp.ofLp g).2) ∈ T.graph := hg
  have hk' : ∀ a b, (a,b) ∈ T.graph →
      ⟪a,(WithLp.ofLp k).1⟫_ℂ + ⟪b,(WithLp.ofLp k).2⟫_ℂ = 0 := by
    intro a b hab
    have h := (Submodule.mem_orthogonal G k).mp hk (WithLp.toLp 2 (a,b)) hab
    simpa [WithLp.prod_inner_apply] using h
  have hadj : ((WithLp.ofLp k).2,-(WithLp.ofLp k).1) ∈ T†.graph := by
    rw [LinearPMap.adjoint_graph_eq_graph_adjoint hT, Submodule.mem_adjoint_iff]
    intro a b hab
    have h := hk' a b hab
    simp only [inner_neg_right,sub_neg_eq_add]
    rw [add_comm]
    exact h
  have hkdom : (WithLp.ofLp k).2 ∈ T†.domain :=
    LinearPMap.mem_domain_iff.mpr ⟨_,hadj⟩
  have hyk : ⟪y,(WithLp.ofLp k).2⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hy _ hkdom
  have hzero : (0 : H) = (WithLp.ofLp g).1 + (WithLp.ofLp k).1 := by
    have h := congrArg (fun p => (WithLp.ofLp p).1) hsum
    simpa using h
  have hyval : y = (WithLp.ofLp g).2 + (WithLp.ofLp k).2 := by
    have h := congrArg (fun p => (WithLp.ofLp p).2) hsum
    simpa using h
  have hk1 : (WithLp.ofLp k).1 = -(WithLp.ofLp g).1 :=
    eq_neg_of_add_eq_zero_right hzero.symm
  have hgk := hk' _ _ hg'
  rw [hk1,inner_neg_right] at hgk
  rw [hyval,inner_add_left] at hyk
  have hr1 := congrArg Complex.re hgk
  have hr2 := congrArg Complex.re hyk
  simp only [← RCLike.re_to_complex,map_add,map_neg,map_zero,
    inner_self_eq_norm_sq] at hr1 hr2
  have ng : 0 ≤ ‖(WithLp.ofLp g).1‖ := norm_nonneg _
  have nk : 0 ≤ ‖(WithLp.ofLp k).2‖ := norm_nonneg _
  have hg1 : (WithLp.ofLp g).1 = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖(WithLp.ofLp k).2‖]
  have hk2 : (WithLp.ofLp k).2 = 0 := by
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖(WithLp.ofLp g).1‖]
  have hg2 : (WithLp.ofLp g).2 = 0 := T.graph_fst_eq_zero_snd hg' hg1
  simpa only [hg2,hk2,zero_add] using hyval

/-- A closed densely defined partial linear map equals its double adjoint. -/
theorem adjoint_adjoint_eq_of_isClosed {T : H →ₗ.[ℂ] H} (hT : HasDenseDomain T)
    (hcl : T.IsClosed) : T†† = T := by
  have hTd := hasDenseDomain_adjoint hT hcl
  have hle : T ≤ T†† := (LinearPMap.adjoint_isFormalAdjoint hT).le_adjoint hTd
  apply LinearPMap.eq_of_eq_graph
  apply le_antisymm
  · intro p hp
    let e : WithLp 2 (H × H) →ₗ[ℂ] H × H :=
      (WithLp.linearEquiv 2 ℂ (H × H)).toLinearMap
    let G : Submodule ℂ (WithLp 2 (H × H)) := T.graph.comap e
    have hG : _root_.IsClosed (G : Set (WithLp 2 (H × H))) :=
      hcl.preimage (WithLp.prod_continuous_ofLp 2 H H)
    obtain ⟨⟨g,k⟩,⟨hg,hk,hsum⟩,-⟩ :=
      existsUnique_add_mem_orthogonal hG (WithLp.toLp 2 p)
    have hk' : ∀ a b, (a,b) ∈ T.graph →
        ⟪a,(WithLp.ofLp k).1⟫_ℂ + ⟪b,(WithLp.ofLp k).2⟫_ℂ = 0 := by
      intro a b hab
      have h := (Submodule.mem_orthogonal G k).mp hk (WithLp.toLp 2 (a,b)) hab
      simpa [WithLp.prod_inner_apply] using h
    have hadj : ((WithLp.ofLp k).2,-(WithLp.ofLp k).1) ∈ T†.graph := by
      rw [LinearPMap.adjoint_graph_eq_graph_adjoint hT, Submodule.mem_adjoint_iff]
      intro a b hab
      have h := hk' a b hab
      simp only [inner_neg_right,sub_neg_eq_add]
      rw [add_comm]
      exact h
    rw [LinearPMap.adjoint_graph_eq_graph_adjoint hTd,Submodule.mem_adjoint_iff] at hp
    have hpK := hp _ _ hadj
    simp only [inner_neg_left] at hpK
    have hkp : ⟪k,WithLp.toLp 2 p⟫_ℂ = 0 := by
      rw [WithLp.prod_inner_apply]
      apply neg_eq_zero.mp
      simpa only [neg_add,sub_eq_add_neg] using hpK
    have hkg : ⟪k,g⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal G k).mp hk g hg)
    rw [hsum,inner_add_right,hkg,zero_add] at hkp
    have hkzero : k = 0 := inner_self_eq_zero.mp hkp
    have hpG : WithLp.toLp 2 p ∈ G := by
      rw [hsum,hkzero,add_zero]
      exact hg
    exact hpG
  · exact LinearPMap.le_graph_of_le hle

/-- Adjoint of the negative of a densely defined operator, including domains. -/
theorem adjoint_neg {T : H →ₗ.[ℂ] H} (hT : HasDenseDomain T) :
    (-T)† = -(T†) := by
  have hneg : HasDenseDomain (-T) := hT
  have hdom : (-T)†.domain = T†.domain := by
    ext u
    rw [mem_adjoint_domain_iff_exists hneg,mem_adjoint_domain_iff_exists hT]
    constructor
    · rintro ⟨g,hg⟩
      refine ⟨-g,fun χ => ?_⟩
      have h := hg χ
      simp only [LinearPMap.neg_apply,inner_neg_right] at h
      rw [inner_neg_left]
      exact (neg_eq_iff_eq_neg).mp h
    · rintro ⟨g,hg⟩
      refine ⟨-g,fun χ => ?_⟩
      rw [LinearPMap.neg_apply,inner_neg_right,inner_neg_left]
      exact congrArg Neg.neg (hg χ)
  apply LinearPMap.ext (f := (-T)†) (g := -(T†)) hdom
  intro u hu hu'
  change (-T)† ⟨u,hu⟩ = -T† ⟨u,hu'⟩
  apply LinearPMap.adjoint_apply_eq hneg
  intro χ
  rw [LinearPMap.neg_apply,inner_neg_left,inner_neg_right]
  exact congrArg Neg.neg (LinearPMap.adjoint_isFormalAdjoint hT ⟨u,hu'⟩ χ)

/-- Scalar shifts preserve closedness, with no bounded-perturbation assumption
left unproved: the shifted graph is an explicit continuous shear preimage. -/
theorem isClosed_subSmul {T : H →ₗ.[ℂ] H} (hcl : T.IsClosed) (b : ℂ) :
    (subSmul T b).IsClosed := by
  have hgraph : ((subSmul T b).graph : Set (H × H)) =
      (fun p : H × H => (p.1,p.2+b • p.1)) ⁻¹' (T.graph : Set (H × H)) := by
    ext ⟨x,y⟩
    change (x,y) ∈ (subSmul T b).graph ↔ (x,y+b • x) ∈ T.graph
    rw [(subSmul T b).mem_graph_iff,T.mem_graph_iff]
    constructor
    · rintro ⟨u,rfl,hu⟩
      exact ⟨u,rfl,sub_eq_iff_eq_add.mp hu⟩
    · rintro ⟨u,rfl,hu⟩
      exact ⟨u,rfl,sub_eq_iff_eq_add.mpr hu⟩
  change _root_.IsClosed ((subSmul T b).graph : Set (H × H))
  rw [hgraph]
  exact hcl.preimage
    (continuous_fst.prodMk (continuous_snd.add (continuous_fst.const_smul b)))

end ACInstability.Continuum
