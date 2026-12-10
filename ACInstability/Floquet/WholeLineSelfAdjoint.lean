/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.WholeLineRestriction

/-! The genuine whole-line derivative is skew-adjoint, and its squared
Laplacian is self-adjoint on exactly weak H²(ℝ). Deficiency vectors vanish
by the actual translated-tail/reflection weak-ODE argument, not an assumed
Fourier or Sobolev realization theorem. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap
namespace ACInstability.Floquet.WholeLine
open ACInstability.Continuum

theorem minimal_maximal_pairing (u : minimalDerivative.domain) (v : maximalDerivative.domain) :
    ⟪(u:WholeLineL2),maximalDerivative v⟫_ℂ=
      -⟪minimalDerivative u,(v:WholeLineL2)⟫_ℂ := by
  have h := LinearPMap.adjoint_isFormalAdjoint minimalDerivative_dense
    (⟨v,v.2⟩ : minimalDerivative†.domain) u
  have hc : ⟪(u:WholeLineL2),minimalDerivative† ⟨v,v.2⟩⟫_ℂ=
      ⟪minimalDerivative u,(v:WholeLineL2)⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h
  change ⟪(u:WholeLineL2),-(minimalDerivative† ⟨v,v.2⟩)⟫_ℂ=_
  rw [inner_neg_right,hc]

theorem minimalDerivative_inner_re_zero (u : minimalDerivative.domain) :
    (⟪(u:WholeLineL2),minimalDerivative u⟫_ℂ).re=0 := by
  have h := minimal_maximal_pairing u ⟨u,minimalDerivative_le_maximal.1 u.2⟩
  have he : maximalDerivative ⟨u,minimalDerivative_le_maximal.1 u.2⟩=minimalDerivative u :=
    (LinearPMap.apply_comp_inclusion minimalDerivative_le_maximal u).symm
  rw [he] at h
  have hr := congrArg Complex.re h
  have hs := inner_re_symm (𝕜:=ℂ) (u:WholeLineL2) (minimalDerivative u)
  simp only [Complex.neg_re] at hr
  change (⟪(u:WholeLineL2),minimalDerivative u⟫_ℂ).re=
    (⟪minimalDerivative u,(u:WholeLineL2)⟫_ℂ).re at hs
  linarith

theorem minimalDerivative_add_norm_ge (u : minimalDerivative.domain) :
    ‖(u:WholeLineL2)‖≤‖minimalDerivative u+(u:WholeLineL2)‖ := by
  have hc : RCLike.re ⟪minimalDerivative u,(u:WholeLineL2)⟫_ℂ=0 := by
    rw [← inner_re_symm]
    exact minimalDerivative_inner_re_zero u
  have h := @norm_add_sq ℂ _ _ _ _ (minimalDerivative u) (u:WholeLineL2)
  rw [hc] at h
  nlinarith [sq_nonneg ‖minimalDerivative u‖,
    norm_nonneg (u:WholeLineL2),norm_nonneg (minimalDerivative u+(u:WholeLineL2))]

theorem ker_adjoint_minimal_add_eq_bot :
    Continuum.ker (subSmul (minimalDerivative†) (-1))=⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  obtain ⟨hdom,hzero⟩ := Continuum.mem_ker.mp hu
  have hmem : u∈maximalDerivative.domain := hdom
  have hmax : maximalDerivative ⟨u,hmem⟩=u := by
    change -(minimalDerivative† ⟨u,hdom⟩)=u
    change minimalDerivative† ⟨u,hdom⟩-(-1:ℂ) • u=0 at hzero
    simp only [neg_one_smul,sub_neg_eq_add] at hzero
    rw [eq_neg_of_add_eq_zero_left hzero,neg_neg]
  have hw := maximalDerivative_hasWeakDerivative ⟨u,hmem⟩
  rw [hmax] at hw
  exact whole_weakODE_growing_zero u hw

theorem range_minimalDerivative_add_eq_top :
    Continuum.range (subSmul minimalDerivative (-1))=⊤ := by
  have hbound (u : minimalDerivative.domain) :
      1*‖(u:WholeLineL2)‖≤‖minimalDerivative u-(-1:ℂ) • (u:WholeLineL2)‖ := by
    simpa only [one_mul,neg_one_smul,sub_neg_eq_add] using minimalDerivative_add_norm_ge u
  have hclosed := isClosed_range_subSmul minimalDerivative_isClosed (-1)
    (by norm_num : (0:ℝ)<1) hbound
  have horth : (Continuum.range (subSmul minimalDerivative (-1)))ᗮ=⊥ := by
    rw [orthogonal_range_subSmul minimalDerivative_dense]
    simpa only [map_neg,map_one] using ker_adjoint_minimal_add_eq_bot
  have hdense := dense_iff_orthogonal_eq_bot.mpr horth
  rw [← hclosed.submodule_topologicalClosure_eq]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mp hdense

theorem exists_minimalDerivative_add_eq (f : WholeLineL2) :
    ∃ v : minimalDerivative.domain,minimalDerivative v+(v:WholeLineL2)=f := by
  have hf : f∈Continuum.range (subSmul minimalDerivative (-1)) := by
    rw [range_minimalDerivative_add_eq_top]
    exact Submodule.mem_top
  obtain ⟨v,hv⟩ := Continuum.mem_range.mp hf
  exact ⟨v,by simpa only [subSmul_apply,neg_one_smul,sub_neg_eq_add] using hv⟩

theorem maximal_mem_minimal (u : maximalDerivative.domain) :
    (u:WholeLineL2)∈minimalDerivative.domain := by
  obtain ⟨v,hv⟩ := exists_minimalDerivative_add_eq (maximalDerivative u+(u:WholeLineL2))
  let w : maximalDerivative.domain := u-⟨v,minimalDerivative_le_maximal.1 v.2⟩
  have hDv : maximalDerivative ⟨v,minimalDerivative_le_maximal.1 v.2⟩=minimalDerivative v :=
    (LinearPMap.apply_comp_inclusion minimalDerivative_le_maximal v).symm
  have hweak : HasWeakDerivative (w:WholeLineL2) (-(w:WholeLineL2)) := by
    have h := maximalDerivative_hasWeakDerivative w
    have hw : maximalDerivative w=-(w:WholeLineL2) := by
      dsimp only [w]
      change maximalDerivative.toFun (u-⟨v,minimalDerivative_le_maximal.1 v.2⟩)=
        -((u:WholeLineL2)-(v:WholeLineL2))
      rw [map_sub]
      change maximalDerivative u-maximalDerivative ⟨v,minimalDerivative_le_maximal.1 v.2⟩=
        -((u:WholeLineL2)-(v:WholeLineL2))
      rw [hDv]
      linear_combination (norm := module) -hv
    rwa [hw] at h
  have hwzero := whole_weakODE_decaying_zero (w:WholeLineL2) hweak
  have huv : (u:WholeLineL2)=(v:WholeLineL2) := sub_eq_zero.mp hwzero
  exact huv.symm ▸ v.2

theorem minimalDerivative_eq_maximal : minimalDerivative=maximalDerivative := by
  have hdom : minimalDerivative.domain=maximalDerivative.domain :=
    le_antisymm minimalDerivative_le_maximal.1 (fun u hu => maximal_mem_minimal ⟨u,hu⟩)
  apply LinearPMap.ext hdom
  intro u hu hu'
  exact minimalDerivative_le_maximal.2 (x:=⟨u,hu⟩) (y:=⟨u,hu'⟩) rfl

theorem minimalDerivative_adjoint : minimalDerivative†= -minimalDerivative := by
  have h := minimalDerivative_eq_maximal
  change minimalDerivative= -(minimalDerivative†) at h
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

def laplacian : WholeLineL2→ₗ.[ℂ]WholeLineL2 := adjointMulSelf minimalDerivative

theorem laplacian_selfAdjoint_positive :
    IsSelfAdjoint laplacian ∧ HasDenseDomain laplacian ∧ IsPositive laplacian :=
  isSelfAdjoint_adjointMulSelf minimalDerivative_dense minimalDerivative_isClosed

theorem mem_laplacian_domain_iff (u : WholeLineL2) :
    u∈laplacian.domain ↔ u∈sobolevH2 := by
  change u∈(pmapMul (minimalDerivative†) minimalDerivative).domain ↔
    u∈(pmapMul maximalDerivative maximalDerivative).domain
  rw [minimalDerivative_adjoint,minimalDerivative_eq_maximal]
  rw [mem_domain_pmapMul_iff,mem_domain_pmapMul_iff]
  rfl
end ACInstability.Floquet.WholeLine
