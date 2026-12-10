/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.WeakODE
public import ACInstability.Continuum.ClosedAdjoint

/-!
The actual zero-boundary derivative plus the identity maps its domain
onto the half-line `L²` space. Its closed range follows from the skew
pairing, and its orthogonal complement vanishes by the proved growing
weak exponential classification. This is the endpoint trace decomposition
foundation, not an assumed boundary regularity statement.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap

namespace ACInstability.Continuum

theorem maximalDerivative_of_H10 (u : sobolevH10) :
    maximalDerivative ⟨u,sobolevH10_le_H1 u.2⟩ = dirichletDerivative u :=
  (LinearPMap.apply_comp_inclusion dirichletDerivative_le_maximal u).symm

/-- Integration by parts with one zero-boundary Sobolev vector. -/
theorem dirichlet_maximal_pairing (u : sobolevH10) (v : sobolevH1) :
    ⟪(u:HalfLineL2),maximalDerivative v⟫_ℂ =
      -⟪dirichletDerivative u,(v:HalfLineL2)⟫_ℂ := by
  have h := LinearPMap.adjoint_isFormalAdjoint dirichletDerivative_dense
    (⟨v,v.2⟩ : dirichletDerivative†.domain) u
  have hc : ⟪(u:HalfLineL2),dirichletDerivative† ⟨v,v.2⟩⟫_ℂ =
      ⟪dirichletDerivative u,(v:HalfLineL2)⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h
  change ⟪(u:HalfLineL2),-(dirichletDerivative† ⟨v,v.2⟩)⟫_ℂ = _
  rw [inner_neg_right, hc]

theorem dirichletDerivative_inner_re_zero (u : sobolevH10) :
    (⟪(u:HalfLineL2),dirichletDerivative u⟫_ℂ).re = 0 := by
  have h := dirichlet_maximal_pairing u ⟨u,sobolevH10_le_H1 u.2⟩
  rw [maximalDerivative_of_H10] at h
  have hr := congrArg Complex.re h
  have hs := inner_re_symm (𝕜 := ℂ) (u:HalfLineL2) (dirichletDerivative u)
  simp only [Complex.neg_re] at hr
  change (⟪(u:HalfLineL2),dirichletDerivative u⟫_ℂ).re =
    (⟪dirichletDerivative u,(u:HalfLineL2)⟫_ℂ).re at hs
  linarith

theorem dirichletDerivative_add_norm_ge (u : sobolevH10) :
    ‖(u:HalfLineL2)‖ ≤ ‖dirichletDerivative u + (u:HalfLineL2)‖ := by
  have hc : RCLike.re ⟪dirichletDerivative u,(u:HalfLineL2)⟫_ℂ = 0 := by
    rw [← inner_re_symm]
    exact dirichletDerivative_inner_re_zero u
  have h := @norm_add_sq ℂ _ _ _ _ (dirichletDerivative u) (u:HalfLineL2)
  rw [hc] at h
  nlinarith [sq_nonneg ‖dirichletDerivative u‖,
    norm_nonneg (u:HalfLineL2), norm_nonneg (dirichletDerivative u + (u:HalfLineL2))]

theorem ker_adjoint_dirichletDerivative_add_eq_bot :
    ker (subSmul (dirichletDerivative†) (-1)) = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  obtain ⟨hdom,hzero⟩ := mem_ker.mp hu
  have hmem : u ∈ maximalDerivative.domain := hdom
  have hmax : maximalDerivative ⟨u,hmem⟩ = u := by
    change -(dirichletDerivative† ⟨u,hdom⟩) = u
    change dirichletDerivative† ⟨u,hdom⟩ - (-1:ℂ) • u = 0 at hzero
    simp only [neg_one_smul, sub_neg_eq_add] at hzero
    rw [eq_neg_of_add_eq_zero_left hzero, neg_neg]
  have hw := maximalDerivative_hasWeakDerivative ⟨u,hmem⟩
  rw [hmax] at hw
  exact weakODE_growing_eq_zero u hw

theorem range_dirichletDerivative_add_eq_top :
    range (subSmul dirichletDerivative (-1)) = ⊤ := by
  have hbound (u : dirichletDerivative.domain) :
      1 * ‖(u:HalfLineL2)‖ ≤ ‖dirichletDerivative u - (-1:ℂ) • (u:HalfLineL2)‖ := by
    simpa only [one_mul, neg_one_smul, sub_neg_eq_add] using
      dirichletDerivative_add_norm_ge u
  have hclosed := isClosed_range_subSmul dirichletDerivative_isClosed (-1)
    (by norm_num : (0:ℝ) < 1) hbound
  have horth : (range (subSmul dirichletDerivative (-1)))ᗮ = ⊥ := by
    rw [orthogonal_range_subSmul dirichletDerivative_dense]
    simpa only [map_neg, map_one] using ker_adjoint_dirichletDerivative_add_eq_bot
  have hdense := dense_iff_orthogonal_eq_bot.mpr horth
  rw [← hclosed.submodule_topologicalClosure_eq]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mp hdense

theorem exists_dirichletDerivative_add_eq (f : HalfLineL2) :
    ∃ v : sobolevH10, dirichletDerivative v + (v:HalfLineL2) = f := by
  have hf : f ∈ range (subSmul dirichletDerivative (-1)) := by
    rw [range_dirichletDerivative_add_eq_top]
    exact Submodule.mem_top
  obtain ⟨v,hv⟩ := mem_range.mp hf
  exact ⟨v, by simpa only [subSmul_apply, neg_one_smul, sub_neg_eq_add] using hv⟩

end ACInstability.Continuum
