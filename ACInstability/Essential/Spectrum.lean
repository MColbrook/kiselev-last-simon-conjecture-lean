/-
Copyright (c) 2026 Spectra Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Bornemann
-/
module
public import ACInstability.Essential.Weyl
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Push

/-! Actual resolvent-set spectrum and the PVM-free Weyl criterion.
The normalization proof is retained from Spectra/Operator/WeylCriterion.lean,
exact revision8dbaaf6728d1342ae16acf79fd7eef7c59b37e63. Bounded inverse
construction adapts the already checked Hilbert6 lower-bound proof to a real
spectral parameter. The spectrum remains the genuine two-sided bounded-inverse
definition `Continuum.pmapSpectrum`, not an approximate-eigenvector definition.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Essential
open ACInstability.Continuum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem shifted_range_dense_of_no_eigen {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (E : ℝ) (hne : ∀ u : A.domain,A u=(E : ℂ) • (u : H) → (u : H)=0) :
    Dense ((Continuum.range (subSmul A (E : ℂ)) : Submodule ℂ H) : Set H) := by
  apply dense_iff_orthogonal_eq_bot.mpr
  rw [orthogonal_range_subSmul hA.dense_domain,LinearPMap.isSelfAdjoint_def.mp hA,
    Complex.conj_ofReal]
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  obtain ⟨hd,hzero⟩ := Continuum.mem_ker.mp hu
  exact hne ⟨u,hd⟩ (sub_eq_zero.mp hzero)

theorem mem_pmapResolventSet_of_boundedBelow_real {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (E : ℝ) {c : ℝ} (hc : 0<c)
    (hbound : ∀ u : A.domain,c*‖(u : H)‖≤‖A u-(E : ℂ) • (u : H)‖) :
    (E : ℂ)∈pmapResolventSet A := by
  have hzero (u : A.domain) (he : A u=(E : ℂ) • (u : H)) : (u : H)=0 := by
    have hb := hbound u
    rw [he,sub_self,norm_zero] at hb
    apply norm_eq_zero.mp
    exact le_antisymm (by nlinarith [norm_nonneg (u : H)]) (norm_nonneg _)
  have hdense := shifted_range_dense_of_no_eigen hA E hzero
  have hclosed := isClosed_range_subSmul hA.isClosed (E : ℂ) hc hbound
  have htop : Continuum.range (subSmul A (E : ℂ))=⊤ := by
    rw [← hclosed.submodule_topologicalClosure_eq]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mp hdense
  let f : A.domain →ₗ[ℂ] H := (subSmul A (E : ℂ)).toFun
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun u hu => by
    apply Subtype.ext
    exact hzero u (sub_eq_zero.mp hu)
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp htop
  let e := LinearEquiv.ofBijective f ⟨hinj,hsurj⟩
  have hb (x : H) : ‖(e.symm x : H)‖≤c⁻¹*‖x‖ := by
    rw [le_inv_mul_iff₀ hc]
    exact (hbound (e.symm x)).trans_eq (congrArg norm (e.apply_symm_apply x))
  exact ⟨(A.domain.subtype ∘ₗ e.symm.toLinearMap).mkContinuous _ hb,
    fun x => (e.symm x).2,fun x => e.apply_symm_apply x,
    fun u => congrArg Subtype.val (e.symm_apply_apply u)⟩

end ACInstability.Essential

namespace ACInstability.Essential
open ACInstability.Continuum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
omit [CompleteSpace H] in
/-- If `A - λ` is not bounded below, normalizing witnesses of the failure at bounds `1/(n+1)`
yields a Weyl sequence: unit vectors with `‖A ψ n - λ ψ n‖ < 1/(n+1) → 0`. -/
private lemma exists_weylSequence_of_not_boundedBelow {A : H →ₗ.[ℂ] H} {lam : ℝ}
    (hbb : ¬ ∃ c : ℝ, 0 < c ∧ ∀ ψ : A.domain, c * ‖(ψ : H)‖ ≤ ‖A ψ - (lam : ℂ) • (ψ : H)‖) :
    ∃ ψ : ℕ → A.domain, Tendsto (fun n => ‖(ψ n : H)‖) atTop (𝓝 1) ∧
      Tendsto (fun n => ‖A (ψ n) - (lam : ℂ) • (ψ n : H)‖) atTop (𝓝 0) := by
  push Not at hbb
  have hseq : ∀ n : ℕ, ∃ ψ : A.domain,
      ‖A ψ - (lam : ℂ) • (ψ : H)‖ < (1 / ((n : ℝ) + 1)) * ‖(ψ : H)‖ :=
    fun n => hbb (1 / ((n : ℝ) + 1)) (by positivity)
  choose ψ0 hψ0 using hseq
  -- strictness forces the witnesses to be nonzero
  have hne : ∀ n, (0 : ℝ) < ‖(ψ0 n : H)‖ := by
    intro n
    by_contra h
    push Not at h
    have h0 : ‖(ψ0 n : H)‖ = 0 := le_antisymm h (norm_nonneg _)
    have hlt := hψ0 n
    rw [h0, mul_zero] at hlt
    exact absurd hlt (not_lt.mpr (norm_nonneg _))
  -- normalize
  set φn : ℕ → A.domain := fun n => (‖(ψ0 n : H)‖ : ℂ)⁻¹ • ψ0 n with _hφn
  have hφnorm : ∀ n, ‖(φn n : H)‖ = 1 := by
    intro n
    change ‖(‖(ψ0 n : H)‖ : ℂ)⁻¹ • (ψ0 n : H)‖ = 1
    rw [norm_smul]
    simp [(hne n).ne']
  have hφeig : ∀ n, ‖A (φn n) - (lam : ℂ) • (φn n : H)‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hAφ : A (φn n) = (‖(ψ0 n : H)‖ : ℂ)⁻¹ • A (ψ0 n) := A.map_smul _ (ψ0 n)
    have hcoe : ((φn n : A.domain) : H) = (‖(ψ0 n : H)‖ : ℂ)⁻¹ • (ψ0 n : H) := rfl
    calc ‖A (φn n) - (lam : ℂ) • (φn n : H)‖
        = ‖(‖(ψ0 n : H)‖ : ℂ)⁻¹‖ * ‖A (ψ0 n) - (lam : ℂ) • (ψ0 n : H)‖ := by
          rw [hAφ, hcoe, smul_comm ((lam : ℂ)) _ _, ← smul_sub, norm_smul]
      _ = ‖(ψ0 n : H)‖⁻¹ * ‖A (ψ0 n) - (lam : ℂ) • (ψ0 n : H)‖ := by
          congr 1
          simp
      _ < ‖(ψ0 n : H)‖⁻¹ * ((1 / ((n : ℝ) + 1)) * ‖(ψ0 n : H)‖) := by
          apply mul_lt_mul_of_pos_left (hψ0 n)
          exact inv_pos.mpr (hne n)
      _ = 1 / ((n : ℝ) + 1) := by
          rw [mul_comm (1 / ((n : ℝ) + 1)), ← mul_assoc, inv_mul_cancel₀ (hne n).ne', one_mul]
  refine ⟨φn, ?_, ?_⟩
  · rw [show (fun n => ‖(φn n : H)‖) = fun _ => (1 : ℝ) from funext hφnorm]
    exact tendsto_const_nhds
  · exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hφeig n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Weyl's criterion.** `λ ∈ spectrum A` iff there is an approximate eigensequence
`ψ : ℕ → A.domain` with `‖ψ n‖ → 1` and `‖A ψ n − λ ψ n‖ → 0` — no weak-nullness required. -/
theorem mem_pmapSpectrum_iff_exists_weylSequence {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (lam : ℝ) :
    (lam : ℂ) ∈ pmapSpectrum A ↔
      ∃ ψ : ℕ → A.domain, Tendsto (fun n => ‖(ψ n : H)‖) atTop (𝓝 1) ∧
        Tendsto (fun n => ‖A (ψ n) - (lam : ℂ) • (ψ n : H)‖) atTop (𝓝 0) := by
  constructor
  · intro hspec
    by_cases hbb : ∃ c : ℝ, 0 < c ∧
        ∀ ψ : A.domain, c * ‖(ψ : H)‖ ≤ ‖A ψ - (lam : ℂ) • (ψ : H)‖
    · obtain ⟨c, hc, hbound⟩ := hbb
      exact absurd
        (mem_pmapResolventSet_of_boundedBelow_real hA lam hc hbound) hspec
    · exact exists_weylSequence_of_not_boundedBelow hbb
  · rintro ⟨ψ, hψ_norm, hψ_eig⟩
    intro hres
    obtain ⟨R, hR⟩ := hres
    have h0 : Tendsto (fun n => ‖(ψ n : H)‖) atTop (𝓝 0) := by
      have hle : ∀ n, ‖(ψ n : H)‖ ≤ ‖R‖ * ‖A (ψ n) - (lam : ℂ) • (ψ n : H)‖ := by
        intro n
        have h1 : R (A (ψ n) - (lam : ℂ) • (ψ n : H)) = (ψ n : H) := hR.leftInverse (ψ n)
        calc ‖(ψ n : H)‖ = ‖R (A (ψ n) - (lam : ℂ) • (ψ n : H))‖ := by rw [h1]
          _ ≤ ‖R‖ * ‖A (ψ n) - (lam : ℂ) • (ψ n : H)‖ := R.le_opNorm _
      have hub : Tendsto (fun n => ‖R‖ * ‖A (ψ n) - (lam : ℂ) • (ψ n : H)‖) atTop (𝓝 0) := by
        simpa using hψ_eig.const_mul ‖R‖
      exact squeeze_zero (fun n => norm_nonneg _) hle hub
    exact absurd (tendsto_nhds_unique hψ_norm h0) (by norm_num)


end ACInstability.Essential

