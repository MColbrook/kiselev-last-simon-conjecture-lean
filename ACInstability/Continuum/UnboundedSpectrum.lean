/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
module

public import ACInstability.Continuum.UnboundedBasic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
The nonreal resolvent of a genuine unbounded self-adjoint operator.
Ported from Hilbert6/Spectral/Unbounded/Spectrum.lean at
hilbert6/hilbert6 commit 55a95a5601becacd418cd8d382593e004fbf8a29.
Original proofs, copyright and Apache-2.0 attribution retained. This subset
ports the resolvent definition, uniqueness, estimates, existence, and reality
of the spectrum; the bounded-spectrum agreement and essential-self-adjoint
criteria from the donor are not included.
-/

@[expose] public section

namespace ACInstability.Continuum

open scoped InnerProductSpace LinearPMap
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/--
A bounded operator B is a two-sided inverse of T − λ𝟙: it maps H into Dom(T), and
(T − λ𝟙)B = 𝟙 on H and B(T − λ𝟙) = 𝟙 on Dom(T).

For a bounded operator, λ is in the resolvent set when T − λ𝟙 has a bounded inverse. For an
unbounded T the operator T − λ𝟙 is defined only on Dom(T), so "bounded inverse" has to be
spelled out: B is defined and bounded on all of H, takes its values in Dom(T), and undoes
T − λ𝟙 from both sides. Such a B is unique when it exists (`existsUnique_isResolvent`) and is
written (T − λ𝟙)⁻¹. For a self-adjoint T and non-real λ it exists
(`mem_pmapResolventSet_of_im_ne_zero`, whose proof bounds its norm by 1/|Im λ|).

Implementation note: the inverse is a predicate on a candidate B rather than an inverse in a
ring, because Mathlib gives the partial maps `H →ₗ.[ℂ] H` no ring structure. The sign follows
the blueprint, B = (T − λ𝟙)⁻¹; Mathlib's `resolvent` for bounded operators inverts λ𝟙 − A
instead, the negative, which is why `pmapResolventSet_toPMap_top` passes through −B.

Blueprint: def:hall-9.16
-/
structure IsResolvent (T : H →ₗ.[ℂ] H) (lam : ℂ) (B : H →L[ℂ] H) : Prop where
  /-- B maps every vector of H into Dom(T). -/
  mem_domain : ∀ ψ : H, B ψ ∈ T.domain
  /-- B is a right inverse: (T − λ𝟙)Bψ = ψ for every ψ in H. -/
  rightInverse : ∀ ψ : H, T ⟨B ψ, mem_domain ψ⟩ - lam • B ψ = ψ
  /-- B is a left inverse on the domain: B(T − λ𝟙)ψ = ψ for every ψ in Dom(T). -/
  leftInverse : ∀ ψ : T.domain, B (T ψ - lam • (ψ : H)) = (ψ : H)

/--
The resolvent set ρ(T) of an operator T: the complex numbers λ for which T − λ𝟙 has a bounded
inverse defined on all of H.

A number λ is in ρ(T) when some bounded B satisfies `IsResolvent T lam B`. For a bounded operator
on all of H this is the usual resolvent set (`pmapResolventSet_toPMap_top`). Its complement is
the spectrum σ(T) (`pmapSpectrum`).

Implementation note: the prefix `pmap` (for `LinearPMap`) separates this from Mathlib's
`resolventSet` for elements of an algebra.

Blueprint: def:hall-9.16
-/
def pmapResolventSet (T : H →ₗ.[ℂ] H) : Set ℂ := {lam | ∃ B : H →L[ℂ] H, IsResolvent T lam B}

/--
The spectrum σ(T) of an operator T: the complex numbers λ for which T − λ𝟙 has no bounded
inverse defined on all of H.

For a self-adjoint observable, σ(T) is the set of values a measurement can return. Besides
eigenvalues it can contain continuous spectrum, such as all of ℝ for the momentum operator on
L²(ℝ): there T − λ𝟙 is injective, but its inverse is not bounded and defined on all of H.
The spectrum of a self-adjoint operator is real (`pmapSpectrum_subset_real`), and for a bounded
operator on all of H it is the usual spectrum (`pmapSpectrum_toPMap_top`).

Implementation note: the complement of `pmapResolventSet`; the prefix `pmap` separates it from
Mathlib's `spectrum`.

Blueprint: def:hall-9.16
-/
def pmapSpectrum (T : H →ₗ.[ℂ] H) : Set ℂ := (pmapResolventSet T)ᶜ

omit [CompleteSpace H] in
/--
The bounded inverse of `T - λ 1` is unique when it exists; this is what licenses the
notation `(T - λ 1)⁻¹`.

Blueprint reference: `lmm:uniqueness-of-resolvent`.
-/
theorem existsUnique_isResolvent {T : H →ₗ.[ℂ] H} {lam : ℂ} (h : lam ∈ pmapResolventSet T) :
    ∃! B : H →L[ℂ] H, IsResolvent T lam B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, hB, fun B' hB' => ContinuousLinearMap.ext fun ψ => ?_⟩
  simpa [hB'.rightInverse ψ] using (hB.leftInverse ⟨B' ψ, hB'.mem_domain ψ⟩).symm

omit [CompleteSpace H] in
/--
The `b²` inequality for a symmetric unbounded operator: for `λ = a + i b` with `a, b`
real, `b² ‖ψ‖² ≤ ‖(T - λ 1) ψ‖²` for every `ψ ∈ Dom(T)`.

This is the unbounded, merely-symmetric counterpart of `lmm:hall-7.8`
(`Hilbert6.Spectral.sq_norm_sub_smul_apply_le`).

Blueprint reference: `lmm:b-squared-inequality-symmetric`.
-/
theorem sq_norm_le_of_isSymmetric {T : H →ₗ.[ℂ] H} (hsym : IsSymmetric T) (a b : ℝ)
    (ψ : T.domain) :
    b ^ 2 * ‖(ψ : H)‖ ^ 2 ≤ ‖T ψ - ((a : ℂ) + (b : ℂ) * Complex.I) • (ψ : H)‖ ^ 2 := by
  have him : (⟪T ψ, (ψ : H)⟫_ℂ).im = 0 := by
    have h := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (T ψ) (ψ : H))
    rw [hsym ψ ψ, Complex.conj_im] at h
    linarith
  have hsplit : T ψ - ((a : ℂ) + (b : ℂ) * Complex.I) • (ψ : H) =
      (T ψ - (a : ℂ) • (ψ : H)) - ((b : ℂ) * Complex.I) • (ψ : H) := by
    rw [add_smul]; abel
  have hcross : RCLike.re ⟪T ψ - (a : ℂ) • (ψ : H), ((b : ℂ) * Complex.I) • (ψ : H)⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, Complex.mul_im, him, ← Complex.ofReal_pow]
  have hnorm : ‖((b : ℂ) * Complex.I) • (ψ : H)‖ ^ 2 = b ^ 2 * ‖(ψ : H)‖ ^ 2 := by
    rw [norm_smul, mul_pow, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [hsplit, @norm_sub_sq ℂ, hcross, hnorm]
  nlinarith [sq_nonneg ‖T ψ - (a : ℂ) • (ψ : H)‖]

omit [CompleteSpace H] in
/--
For a symmetric `T`, `|Im λ| ‖ψ‖ ≤ ‖(T - λ 1) ψ‖` for every `ψ ∈ Dom(T)`: the square root
of the `b²` inequality `sq_norm_le_of_isSymmetric`.

Blueprint reference: `thrm:hall-9.17`.
-/
theorem abs_im_mul_norm_le_of_isSymmetric {T : H →ₗ.[ℂ] H} (hsym : IsSymmetric T) (lam : ℂ)
    (ψ : T.domain) : |lam.im| * ‖(ψ : H)‖ ≤ ‖T ψ - lam • (ψ : H)‖ := by
  have h := sq_norm_le_of_isSymmetric hsym lam.re lam.im ψ
  rw [Complex.re_add_im] at h
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp
    (by rwa [mul_pow, sq_abs])

omit [CompleteSpace H] in
/--
For a symmetric `T` and non-real `λ`, the operator `T - λ 1` is injective.

Blueprint reference: `thrm:hall-9.17`.
-/
theorem ker_subSmul_eq_bot {T : H →ₗ.[ℂ] H} (hsym : IsSymmetric T) {lam : ℂ}
    (hlam : lam.im ≠ 0) : ker (subSmul T lam) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun ψ hψ => ?_
  obtain ⟨h, h0⟩ := mem_ker.mp hψ
  have hb := abs_im_mul_norm_le_of_isSymmetric hsym lam ⟨ψ, h⟩
  change _ ≤ ‖subSmul T lam ⟨ψ, h⟩‖ at hb
  rw [h0, norm_zero] at hb
  have hpos : 0 < |lam.im| := abs_pos.mpr hlam
  exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg ψ]) (norm_nonneg _))

/--
For a self-adjoint `T` and non-real `λ`, the operator `T - λ 1` maps `Dom(T)` onto `H`.

Blueprint reference: `thrm:hall-9.17`.
-/
theorem range_subSmul_eq_top {T : H →ₗ.[ℂ] H} (hsa : IsSelfAdjoint T) {lam : ℂ}
    (hlam : lam.im ≠ 0) : range (subSmul T lam) = ⊤ := by
  have hT : HasDenseDomain T := hsa.dense_domain
  have hadj : T† = T := LinearPMap.isSelfAdjoint_def.mp hsa
  have hsym : IsSymmetric T := (isSymmetric_iff_le_adjoint hT).mpr hadj.ge
  have hdense : Dense ((range (subSmul T lam) : Submodule ℂ H) : Set H) :=
    dense_iff_orthogonal_eq_bot.mpr <| by
      rw [orthogonal_range_subSmul hT, hadj]
      exact ker_subSmul_eq_bot hsym (by simpa using hlam)
  have hclosed := isClosed_range_subSmul hsa.isClosed lam (abs_pos.mpr hlam)
    (abs_im_mul_norm_le_of_isSymmetric hsym lam)
  rw [← hclosed.submodule_topologicalClosure_eq]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mp hdense

/--
For a self-adjoint `T`, every non-real `λ` lies in the resolvent set of `T`: the inverse
of the bijection `T - λ 1 : Dom(T) → H` is bounded by `1 / |Im λ|`.

Blueprint reference: `thrm:hall-9.17`.
-/
theorem mem_pmapResolventSet_of_im_ne_zero {T : H →ₗ.[ℂ] H} (hsa : IsSelfAdjoint T)
    {lam : ℂ} (hlam : lam.im ≠ 0) : lam ∈ pmapResolventSet T := by
  have hT : HasDenseDomain T := hsa.dense_domain
  have hsym : IsSymmetric T :=
    (isSymmetric_iff_le_adjoint hT).mpr (LinearPMap.isSelfAdjoint_def.mp hsa).ge
  set f : T.domain →ₗ[ℂ] H := (subSmul T lam).toFun
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx => by
    have h : (x : H) ∈ ker (subSmul T lam) := mem_ker.mpr ⟨x.2, hx⟩
    rw [ker_subSmul_eq_bot hsym hlam] at h
    exact Subtype.ext ((Submodule.mem_bot ℂ).mp h)
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp (range_subSmul_eq_top hsa hlam)
  set e := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  have hpos : 0 < |lam.im| := abs_pos.mpr hlam
  have hbound (x : H) : ‖(e.symm x : H)‖ ≤ |lam.im|⁻¹ * ‖x‖ := by
    rw [le_inv_mul_iff₀ hpos]
    have h := abs_im_mul_norm_le_of_isSymmetric hsym lam (e.symm x)
    have hx : f (e.symm x) = x := e.apply_symm_apply x
    exact h.trans_eq (congrArg norm hx)
  refine ⟨(T.domain.subtype ∘ₗ e.symm.toLinearMap).mkContinuous _ hbound,
    fun ψ => (e.symm ψ).2, fun ψ => e.apply_symm_apply ψ,
    fun ψ => congrArg Subtype.val (e.symm_apply_apply ψ)⟩

/--
The spectrum of a self-adjoint operator is contained in the real line.

This is why self-adjoint operators model observables: every possible measured value is real.
For non-real λ = a + ib the estimate |b| ‖ψ‖ ≤ ‖(T − λ𝟙)ψ‖ on Dom(T), which needs only symmetry
(`abs_im_mul_norm_le_of_isSymmetric`), makes T − λ𝟙 injective with closed range; its range is
also dense, because its orthogonal complement is Ker(T\* − λ̄𝟙) = Ker(T − λ̄𝟙) = {0}. So T − λ𝟙
maps Dom(T) onto H and its inverse is bounded by 1/|b|.

Implementation note: density of `T.domain` is not a separate hypothesis, since it follows from
self-adjointness (Mathlib's `IsSelfAdjoint.dense_domain`). The real line is the set of z with
`z.im = 0`.

Blueprint: thrm:hall-9.17
-/
theorem pmapSpectrum_subset_real {T : H →ₗ.[ℂ] H} (hsa : IsSelfAdjoint T) :
    pmapSpectrum T ⊆ {z : ℂ | z.im = 0} :=
  fun _ hz => by_contra fun him => hz (mem_pmapResolventSet_of_im_ne_zero hsa him)


end ACInstability.Continuum
