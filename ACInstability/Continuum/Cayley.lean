/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
module

public import ACInstability.Continuum.UnboundedSpectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Measurability
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
The scalar and actual operator Cayley transform, ported from
Hilbert6/Spectral/Unbounded/Cayley.lean at hilbert6/hilbert6
55a95a5601becacd418cd8d382593e004fbf8a29. Original proofs and
Apache-2.0 copyright are retained. The port stops before the donor's
PVM-dependent development; the present project's bounded Borel/PVM port
is used separately. One local identity-operator application lemma replaces
the donor bounded-spectral convenience import.
-/

@[expose] public section

namespace ACInstability.Continuum

open scoped InnerProductSpace LinearPMap
open Filter Topology ContinuousLinearMap MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem clm_one_apply (x : H) : (1 : H →L[ℂ] H) x = x := rfl

/-!
### Unitary operators
-/

/--
A unitary operator satisfies `U* U = U U* = 1`; in particular it is normal.

Blueprint reference: `lmm:unitary-is-normal`.
-/
theorem unitary_mul_adjoint {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    ContinuousLinearMap.adjoint U * U = 1 ∧ U * ContinuousLinearMap.adjoint U = 1 ∧
      IsStarNormal U := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  refine ⟨Unitary.star_mul_self_of_mem hU, Unitary.mul_star_self_of_mem hU, ⟨?_⟩⟩
  rw [Commute, SemiconjBy, Unitary.star_mul_self_of_mem hU, Unitary.mul_star_self_of_mem hU]

/-!
### The scalar Cayley map
-/

/--
The unit circle in ℂ with the point 1 removed: the image of the real line under the Cayley map.

The spectrum of a unitary operator lies on the unit circle. The Cayley map C sends ℝ
bijectively onto this set (`bijOn_cayleyMap`), so the spectrum of the Cayley transform of a
self-adjoint operator, with the point 1 removed, corresponds to the spectrum of the operator
(`cayleyMap_image_spectrum`).

Blueprint: lmm:cayley-map
-/
def unitCircleMinusOne : Set ℂ := {u : ℂ | ‖u‖ = 1} \ {1}

/--
The Cayley map C(x) = (x + i)/(x − i), which sends the real line onto the unit circle with the
point 1 removed.

It is the scalar version of the Cayley transform: substituting a self-adjoint operator A for x
gives the unitary operator U = (A + i𝟙)(A − i𝟙)⁻¹. Since |x + i| = |x − i| for real x, C(x) has
modulus 1, and C(x) = 1 is impossible; as x runs from −∞ to +∞, C(x) goes once around the
circle, starting and ending at 1. C is continuous (`continuous_cayleyMap`) and bijective onto
`unitCircleMinusOne` (`bijOn_cayleyMap`), with inverse `cayleyInv`.

Blueprint: lmm:cayley-map
-/
noncomputable def cayleyMap (x : ℝ) : ℂ := ((x : ℂ) + Complex.I) / ((x : ℂ) - Complex.I)

/--
The inverse Cayley map D(u) = i(u + 1)/(u − 1), taken as a real number.

On the unit circle with 1 removed, D is real-valued (`cayleyInv_ofReal`) and inverts the Cayley
map C (`cayleyInv_cayleyMap`, `cayleyMap_cayleyInv`). Integrating D against the spectral
measure of the Cayley transform U recovers the self-adjoint operator A
(`pmapIntegral_cayleyInv_eq`); this is how the spectral theorem for A is obtained from that of
U.

Implementation note: the value is the real part of i(u + 1)/(u − 1), so that D is a total
function ℂ → ℝ. Off the unit circle minus 1 the value has no meaning (at u = 1 it is 0, by
Lean's convention for division by zero); it is continuous on `unitCircleMinusOne`
(`continuousOn_cayleyInv`) and measurable on ℂ (`measurable_cayleyInv`).

Blueprint: lmm:cayley-map
-/
noncomputable def cayleyInv (u : ℂ) : ℝ := (Complex.I * (u + 1) / (u - 1)).re

/--
`C` lands in the unit circle minus `1`.

Blueprint reference: `lmm:cayley-map`.
-/
theorem cayleyMap_mem (x : ℝ) : cayleyMap x ∈ unitCircleMinusOne := by
  have h : (x : ℂ) - Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  refine ⟨?_, fun h1 => ?_⟩
  · have : ‖(x : ℂ) + Complex.I‖ = ‖(x : ℂ) - Complex.I‖ := by
      rw [← Complex.norm_conj]; simp [sub_eq_add_neg]
    simp only [Set.mem_ofPred_eq, cayleyMap, norm_div, this]
    exact div_self (norm_ne_zero_iff.mpr h)
  · simp only [Set.mem_singleton_iff, cayleyMap, div_eq_one_iff_eq h] at h1
    have := congrArg Complex.im h1
    norm_num at this

/--
`C` is continuous, hence Borel measurable.

Blueprint reference: `lmm:cayley-map`.
-/
theorem continuous_cayleyMap : Continuous cayleyMap :=
  Continuous.div (by fun_prop) (by fun_prop)
    fun x h => by simpa using congrArg Complex.im h

/--
`D` is continuous on its domain, hence Borel measurable there.

Blueprint reference: `lmm:cayley-map`.
-/
theorem continuousOn_cayleyInv : ContinuousOn cayleyInv unitCircleMinusOne :=
  Complex.continuous_re.comp_continuousOn <|
    ContinuousOn.div₀ (f := fun u : ℂ => Complex.I * (u + 1)) (g := fun u : ℂ => u - 1)
      (continuous_const.mul (continuous_id.add continuous_const)).continuousOn
      (continuous_id.sub continuous_const).continuousOn
      fun _ hu h => hu.2 (sub_eq_zero.mp h)

/--
On the unit circle minus `1`, `i (u+1)/(u-1)` is real, so `cayleyInv` loses no information.

Blueprint reference: `lmm:cayley-map`.
-/
theorem cayleyInv_ofReal {u : ℂ} (hu : u ∈ unitCircleMinusOne) :
    ((cayleyInv u : ℝ) : ℂ) = Complex.I * (u + 1) / (u - 1) := by
  obtain ⟨hn, h1⟩ := hu
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hu0 : u ≠ 0 := by rintro rfl; simp at hn
  have hc : (starRingEnd ℂ) u = u⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]; simp
  have hu1' : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  exact Complex.conj_eq_iff_re.mp (by
    simp only [map_div₀, map_mul, map_add, map_sub, map_one, Complex.conj_I, hc]
    field_simp
    ring)

/--
`D ∘ C = id` on `ℝ`.

Blueprint reference: `lmm:cayley-map`.
-/
theorem cayleyInv_cayleyMap (x : ℝ) : cayleyInv (cayleyMap x) = x := by
  have h : (x : ℂ) - Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hp : cayleyMap x + 1 = 2 * x / ((x : ℂ) - Complex.I) := by
    rw [cayleyMap, div_add_one h]; ring
  have hm : cayleyMap x - 1 = 2 * Complex.I / ((x : ℂ) - Complex.I) := by
    rw [cayleyMap, div_sub_one h]; ring
  have : Complex.I * (cayleyMap x + 1) / (cayleyMap x - 1) = x := by
    rw [hp, hm, mul_div_assoc, div_div_div_cancel_right₀ h]
    field_simp
  simp [cayleyInv, this]

/--
`C ∘ D = id` on the unit circle minus `1`.

Blueprint reference: `lmm:cayley-map`.
-/
theorem cayleyMap_cayleyInv {u : ℂ} (hu : u ∈ unitCircleMinusOne) :
    cayleyMap (cayleyInv u) = u := by
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu.2
  rw [cayleyMap, cayleyInv_ofReal hu]
  have hp : Complex.I * (u + 1) / (u - 1) + Complex.I = 2 * Complex.I * u / (u - 1) := by
    field_simp; ring
  have hm : Complex.I * (u + 1) / (u - 1) - Complex.I = 2 * Complex.I / (u - 1) := by
    field_simp; ring
  rw [hp, hm, div_div_div_cancel_right₀ hu1]
  field_simp

/--
`C` is a bijection of `ℝ` onto the unit circle minus `1`.

Blueprint reference: `lmm:cayley-map`.
-/
theorem bijOn_cayleyMap : Set.BijOn cayleyMap Set.univ unitCircleMinusOne :=
  Set.InvOn.bijOn (f' := cayleyInv)
    ⟨fun x _ => cayleyInv_cayleyMap x, fun _ hu => cayleyMap_cayleyInv hu⟩
    (fun x _ => cayleyMap_mem x) (fun _ _ => Set.mem_univ _)

/-!
### The Cayley transform of a self-adjoint operator
-/

/--
A bounded operator U is the Cayley transform of an operator A, with B the bounded inverse of
A − i𝟙: U = (A + i𝟙)(A − i𝟙)⁻¹, that is Uψ = (A + i𝟙)Bψ for every ψ.

The Cayley transform turns an unbounded self-adjoint operator into a bounded unitary one, in the
way the Cayley map turns the real line into the unit circle. For self-adjoint A the inverse B
exists (i is not in the spectrum of A), U is unitary, U − 𝟙 is injective with range Dom(A), and
A can be recovered as i(U + 𝟙)(U − 𝟙)⁻¹ (`exists_isCayleyTransform`). The spectral theorem for
the bounded normal operator U then yields that of A.

Implementation note: the structure records the inverse B as data alongside U, because the
formula for U applies A to Bψ, which lies in Dom(A). The operator U is determined by A
(`IsCayleyTransform.unitary_eq`).

Blueprint: thrm:hall-10.28
-/
structure IsCayleyTransform (A : H →ₗ.[ℂ] H) (B U : H →L[ℂ] H) : Prop where
  /-- B is the bounded two-sided inverse of A − i𝟙. -/
  isResolvent : IsResolvent A Complex.I B
  /-- Uψ = (A + i𝟙)Bψ = A(Bψ) + iBψ for every ψ. -/
  apply_eq : ∀ ψ : H, U ψ = A ⟨B ψ, isResolvent.mem_domain ψ⟩ + Complex.I • B ψ

omit [CompleteSpace H] in
/--
For a symmetric `A` and `ψ ∈ Dom(A)`, `‖(A + i 1) ψ‖ = ‖(A - i 1) ψ‖`: both squares equal
`‖A ψ‖² + ‖ψ‖²`, the cross terms cancelling by symmetry.

Blueprint reference: `thrm:hall-10.28`.
-/
theorem norm_add_I_smul_eq_norm_sub_I_smul {A : H →ₗ.[ℂ] H} (hsym : IsSymmetric A)
    (ψ : A.domain) : ‖A ψ + Complex.I • (ψ : H)‖ = ‖A ψ - Complex.I • (ψ : H)‖ := by
  have him : (⟪A ψ, (ψ : H)⟫_ℂ).im = 0 := by
    have h := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (A ψ) (ψ : H))
    rw [hsym ψ ψ, Complex.conj_im] at h
    linarith
  have hcross : RCLike.re ⟪A ψ, Complex.I • (ψ : H)⟫_ℂ = 0 := by
    rw [inner_smul_right]; simp [him]
  have h1 := @norm_add_sq ℂ _ _ _ _ (A ψ) (Complex.I • (ψ : H))
  have h2 := @norm_sub_sq ℂ _ _ _ _ (A ψ) (Complex.I • (ψ : H))
  rw [hcross] at h1 h2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)

/--
Every self-adjoint operator A has a Cayley transform U = (A + i𝟙)(A − i𝟙)⁻¹, and U is unitary.

In detail, with B = (A − i𝟙)⁻¹, which exists because i is not in the spectrum of A:

1. U is unitary;
2. U − 𝟙 is injective;
3. the range of U − 𝟙 is Dom(A), and A(U − 𝟙)χ = i(U + 𝟙)χ for every χ, that is
   A = i(U + 𝟙)(U − 𝟙)⁻¹ on Dom(A);
4. U − 𝟙 = 2iB.

Unitarity rests on ‖(A + i𝟙)ψ‖ = ‖(A − i𝟙)ψ‖ for ψ in Dom(A), which holds because A is
symmetric (`norm_add_I_smul_eq_norm_sub_I_smul`). Point 3 does not say that 1 is outside the
spectrum of U: (U − 𝟙)⁻¹ is defined only on Dom(A) and is unbounded when A is.

Blueprint: thrm:hall-10.28
-/
theorem exists_isCayleyTransform {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    ∃ B U : H →L[ℂ] H, IsCayleyTransform A B U ∧
      U ∈ unitary (H →L[ℂ] H) ∧
      Function.Injective ⇑(U - 1) ∧
      Set.range ⇑(U - 1) = (A.domain : Set H) ∧
      (∀ (χ : H) (h : (U - 1) χ ∈ A.domain),
        A ⟨(U - 1) χ, h⟩ = Complex.I • (U + 1) χ) ∧
      U - 1 = (2 * Complex.I) • B := by
  have hsym : IsSymmetric A :=
    (isSymmetric_iff_le_adjoint hA.dense_domain).mpr (LinearPMap.isSelfAdjoint_def.mp hA).ge
  obtain ⟨B, hB⟩ := mem_pmapResolventSet_of_im_ne_zero hA (lam := Complex.I) (by simp)
  obtain ⟨B', hB'⟩ := mem_pmapResolventSet_of_im_ne_zero hA (lam := -Complex.I) (by simp)
  have happly : ∀ ψ : H, (1 + (2 * Complex.I) • B) ψ =
      A ⟨B ψ, hB.mem_domain ψ⟩ + Complex.I • B ψ := fun ψ => by
    have h := hB.rightInverse ψ
    rw [add_apply, clm_one_apply, smul_apply]
    linear_combination (norm := module) (-1 : ℂ) • h
  set U : H →L[ℂ] H := 1 + (2 * Complex.I) • B with hUdef
  have hU1 : U - 1 = (2 * Complex.I) • B := by rw [hUdef]; abel
  have hBinj : Function.Injective B := fun x y hxy => by
    rw [← hB.rightInverse x, ← hB.rightInverse y]; simp_rw [hxy]
  have hnorm : ∀ ψ, ‖U ψ‖ = ‖ψ‖ := fun ψ => by
    rw [happly]
    exact (norm_add_I_smul_eq_norm_sub_I_smul hsym ⟨B ψ, hB.mem_domain ψ⟩).trans
      (congrArg norm (hB.rightInverse ψ))
  have hsurj : Function.Surjective U := fun φ => by
    refine ⟨A ⟨B' φ, hB'.mem_domain φ⟩ - Complex.I • B' φ, ?_⟩
    have h := hB.leftInverse ⟨B' φ, hB'.mem_domain φ⟩
    simp only at h
    rw [happly]
    simp_rw [h]
    simpa [sub_eq_add_neg] using hB'.rightInverse φ
  refine ⟨B, U, ⟨hB, happly⟩, ?_, ?_, ?_, ?_, hU1⟩
  · let e : H ≃ₗᵢ[ℂ] H :=
      LinearIsometryEquiv.ofSurjective ⟨(U : H →ₗ[ℂ] H), hnorm⟩ hsurj
    exact (Unitary.linearIsometryEquiv.symm e).2
  · rw [hU1]
    exact fun x y hxy => hBinj (smul_right_injective H (by simp) hxy)
  · ext x
    rw [hU1]
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, rfl⟩
      exact A.domain.smul_mem _ (hB.mem_domain y)
    · refine ⟨(2 * Complex.I)⁻¹ • (A ⟨x, hx⟩ - Complex.I • x), ?_⟩
      rw [smul_apply, map_smul, hB.leftInverse ⟨x, hx⟩, smul_inv_smul₀ (by simp)]
  · intro χ h
    have hx : (⟨(U - 1) χ, h⟩ : A.domain) = (2 * Complex.I) • ⟨B χ, hB.mem_domain χ⟩ := by
      ext; simp [hU1]
    have h1 := hB.rightInverse χ
    rw [hx, LinearPMap.map_smul, add_apply, clm_one_apply, happly]
    linear_combination (norm := module) Complex.I • h1


theorem measurable_cayleyInv : Measurable cayleyInv := by
  have h1 : Measurable (fun u : ℂ => Complex.I * (u + 1)) :=
    (continuous_const.mul (continuous_id.add continuous_const)).measurable
  have h2 : Measurable (fun u : ℂ => u - 1) :=
    (continuous_id.sub continuous_const).measurable
  exact Complex.continuous_re.measurable.comp (h1.div h2)


end ACInstability.Continuum
