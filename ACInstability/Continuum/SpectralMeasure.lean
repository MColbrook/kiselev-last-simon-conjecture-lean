/-
Copyright (c) 2026 Matthew J. Colbrook.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ACInstability.Continuum.Cayley
public import ACInstability.Continuum.RobinAction
public import ACInstability.Spectral.Vendor.PVM

/-!
Real projection-valued measures obtained from the actual unbounded
self-adjoint operators by their unitary Cayley transforms. The bounded
Borel calculus/PVM is the attributed Anderson/TauCeti port; the unbounded
Cayley existence theorem is the attributed Hilbert6 port.

The zero mass at the exceptional Cayley point is proved, rather than
assumed. Resolvent representation is the next bridge needed to use these
measures as the operator's spectral measures in downstream arguments.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace LinearPMap ENNReal
open MeasureTheory

namespace TauCeti.BorelCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {a : H →L[ℂ] H}

/-- A spectral atom can occur only at an eigenvalue. This implication is
proved from Borel multiplicativity and injectivity of `a - λ`. -/
theorem diagMeasure_atom_eq_zero_of_injective (ha : IsStarNormal a) (lam : ℂ)
    (hinj : Function.Injective (a - lam • (1 : H →L[ℂ] H))) (ξ : H) :
    diagMeasure ha ξ {w : spectrum ℂ a | (w:ℂ) = lam} = 0 := by
  let S : Set (spectrum ℂ a) := {w | (w:ℂ) = lam}
  have hS : MeasurableSet S :=
    (isClosed_eq continuous_subtype_val continuous_const).measurableSet
  have h1 : IsBddMeasurable (fun _ : spectrum ℂ a => (1:ℂ)) :=
    IsBddMeasurable.of_continuous 1
  have h0 : IsBddMeasurable (fun _ : spectrum ℂ a => (0:ℂ)) :=
    IsBddMeasurable.of_continuous 0
  let hq := (isBddMeasurable_coord (a := a)).add (h1.const_smul (-lam))
  let hp := isBddMeasurable_indicator (a := a) hS
  let P := borelCalculus ha hp
  have hqval : borelCalculus ha hq = a - lam • (1 : H →L[ℂ] H) := by
    rw [borelCalculus_add ha (isBddMeasurable_coord (a := a)) (h1.const_smul (-lam)),
      borelCalculus_coord ha, borelCalculus_const_smul ha (-lam) h1,
      borelCalculus_one ha h1]
    simp only [neg_smul, sub_eq_add_neg]
  have hsymb : (fun w : spectrum ℂ a => ((w:ℂ) + (-lam)*1) *
      S.indicator (fun _ => (1:ℂ)) w) = fun _ => 0 := by
    funext w
    by_cases hw : w ∈ S
    · have heq : (w:ℂ) = lam := hw
      simp [hw, heq]
    · simp [hw]
  have hzero : borelCalculus ha (hq.mul hp) = 0 := by
    have hc := borelCalculus_congr_ae ha (hq.mul hp) h0
      (fun η => Filter.Eventually.of_forall (fun w => congrFun hsymb w))
    exact hc.trans (borelCalculus_zero ha h0)
  have hQP : (a - lam • (1 : H →L[ℂ] H)) * P = 0 := by
    rw [← hqval, ← borelCalculus_mul]
    exact hzero
  have hP : P = 0 := by
    ext η
    apply hinj
    have h := congrArg (fun T : H →L[ℂ] H => T η) hQP
    simpa only [mul_apply_eq_comp, zero_apply, map_zero] using h
  have hi := inner_borelCalculus_self ha hp ξ
  change ⟪ξ, P ξ⟫_ℂ = _ at hi
  rw [hP, zero_apply, inner_zero_right, integral_indicator_const _ hS] at hi
  have hz : ((diagMeasure ha ξ S).toReal : ℂ) = 0 := by
    simpa only [Complex.real_smul, mul_one, measureReal_def] using hi.symm
  have hz' : (diagMeasure ha ξ S).toReal = 0 := Complex.ofReal_eq_zero.mp hz
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz').resolve_right (measure_ne_top _ _)

end TauCeti.BorelCalculus

namespace ACInstability.Continuum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Constructed Cayley data, including the operator-domain recovery. -/
structure CayleyRealization (A : H →ₗ.[ℂ] H) where
  resolvent : H →L[ℂ] H
  unitaryOperator : H →L[ℂ] H
  transform : IsCayleyTransform A resolvent unitaryOperator
  mem_unitary : unitaryOperator ∈ unitary (H →L[ℂ] H)
  difference_injective : Function.Injective ⇑(unitaryOperator - 1)
  difference_range : Set.range ⇑(unitaryOperator - 1) = (A.domain : Set H)
  recovery : ∀ (χ : H) (h : (unitaryOperator - 1) χ ∈ A.domain),
    A ⟨(unitaryOperator - 1) χ, h⟩ = Complex.I • (unitaryOperator + 1) χ
  difference_eq : unitaryOperator - 1 = (2 * Complex.I) • resolvent

/-- Every field is supplied by the kernel-checked Cayley existence theorem. -/
def cayleyRealization {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) : CayleyRealization A :=
  Classical.choice (by
    obtain ⟨B, U, hT, hU, hI, hR, hA, hD⟩ := exists_isCayleyTransform hA
    exact ⟨⟨B, U, hT, hU, hI, hR, hA, hD⟩⟩)

namespace CayleyRealization

variable {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)

theorem isStarNormal : IsStarNormal C.unitaryOperator :=
  (unitary_mul_adjoint C.mem_unitary).2.2

/-- The measurable inverse-Cayley coordinate on the unitary spectrum. -/
def realCoordinate (w : spectrum ℂ C.unitaryOperator) : ℝ := cayleyInv w

theorem realCoordinate_measurable : Measurable C.realCoordinate :=
  measurable_cayleyInv.comp measurable_subtype_coe

/-- The actual real PVM obtained from this operator's Cayley transform. -/
def realPVM : TauCeti.ProjValMeasure H :=
  TauCeti.BorelCalculus.toProjValMeasure C.isStarNormal C.realCoordinate_measurable

theorem realPVM_diag (ξ : H) :
    C.realPVM.diag ξ = Measure.map C.realCoordinate
      (TauCeti.BorelCalculus.diagMeasure C.isStarNormal ξ) := rfl

/-- There is no exceptional mass at the Cayley point `1`, even when `1`
belongs to the continuous spectrum of the unitary transform. -/
theorem cayley_atom_one_eq_zero (ξ : H) :
    TauCeti.BorelCalculus.diagMeasure C.isStarNormal ξ
      {w : spectrum ℂ C.unitaryOperator | (w:ℂ) = 1} = 0 := by
  apply TauCeti.BorelCalculus.diagMeasure_atom_eq_zero_of_injective
    C.isStarNormal 1
  simpa only [one_smul] using C.difference_injective

end CayleyRealization

/-- The real PVM constructed from a self-adjoint unbounded operator. -/
def unboundedPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) : TauCeti.ProjValMeasure H :=
  (cayleyRealization hA).realPVM

/-- Concrete half-line Schrödinger PVM for every fixed Dirichlet/Robin
endpoint condition and bounded real potential. -/
def schrodingerPVM (boundary : LeftBoundary) (V : BoundedRealPotential) :
    TauCeti.ProjValMeasure HalfLineL2 :=
  unboundedPVM (schrodinger_isSelfAdjoint boundary V)

end ACInstability.Continuum
