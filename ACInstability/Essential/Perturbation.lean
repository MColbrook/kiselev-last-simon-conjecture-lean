module
public import ACInstability.Essential.Weyl

/-! A generic bounded multiplier/resolvent perturbation adapter. Keeping the
operator and Cayley realization abstract avoids expanding concrete Sobolev
domains inside the kernel when applying the genuine Weyl perturbation proof.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Essential
open ACInstability.Continuum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem multiplier_resolvent_left_inverse {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (C : CayleyRealization A) (V : H →L[ℂ] H) (u : A.domain) :
    (V.comp (C.resolventOperator Complex.I (by simp)))
      (A u-Complex.I • (u : H))=V (u : H) :=
  congrArg V ((C.resolventOperator_isResolvent hA Complex.I (by simp)).leftInverse u)

theorem essSpectrum_eq_of_compact_multiplier_resolvent {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hdom : A.domain=B.domain)
    (V : H →L[ℂ] H) (C : CayleyRealization A)
    (hcompact : IsCompactOperator (V.comp (C.resolventOperator Complex.I (by simp))))
    (haction : ∀ (u : H) (hu : u∈A.domain),
      B ⟨u,hdom ▸ hu⟩-A ⟨u,hu⟩=V u) :
    essSpectrum hA=essSpectrum hB := by
  apply essSpectrum_eq_of_isCompactOperator_perturb hA hB hdom
    (V.comp (C.resolventOperator Complex.I (by simp))) hcompact
  intro u hu
  exact (haction u hu).trans (multiplier_resolvent_left_inverse hA C V ⟨u,hu⟩).symm

theorem essSpectrum_eq_of_compact_multiplier_resolvent_of_action {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hdom : A.domain=B.domain)
    (V : H →L[ℂ] H) (C : CayleyRealization A)
    (hcompact : IsCompactOperator (V.comp (C.resolventOperator Complex.I (by simp))))
    (haction : ∀ (u : H) (huA : u∈A.domain) (huB : u∈B.domain),
      B ⟨u,huB⟩-A ⟨u,huA⟩=V u) :
    essSpectrum hA=essSpectrum hB :=
  essSpectrum_eq_of_compact_multiplier_resolvent hA hB hdom V C hcompact
    (fun u hu => haction u hu (hdom ▸ hu))

end ACInstability.Essential
