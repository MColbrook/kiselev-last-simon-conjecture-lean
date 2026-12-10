/-
Copyright (c) 2026 Matthew J. Colbrook.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ACInstability.Continuum.SpectralMeasure
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
The constructed real PVM is linked to the actual unbounded operator by
the resolvent formula at every nonreal complex energy. The rational symbol
on the Cayley circle extends continuously across `1`; the exceptional point
has zero spectral mass, as proved in `SpectralMeasure`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace LinearPMap ENNReal
open MeasureTheory

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

namespace ACInstability.Continuum.CayleyRealization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)

def coordinateSymbol : C(spectrum ℂ C.unitaryOperator, ℂ) :=
  (ContinuousMap.id ℂ).restrict (spectrum ℂ C.unitaryOperator)

/-- Denominator of the rational resolvent symbol on the Cayley circle. -/
def denominatorSymbol (z : ℂ) : C(spectrum ℂ C.unitaryOperator, ℂ) :=
  Complex.I • (C.coordinateSymbol + 1) - z • (C.coordinateSymbol - 1)

theorem denominatorSymbol_ne_zero (z : ℂ) (hz : z.im ≠ 0)
    (w : spectrum ℂ C.unitaryOperator) : C.denominatorSymbol z w ≠ 0 := by
  intro h
  change Complex.I * ((w:ℂ)+1) - z*((w:ℂ)-1) = 0 at h
  by_cases hw : (w:ℂ) = 1
  · simp [hw] at h
  · have hcircle : (w:ℂ) ∈ unitCircleMinusOne :=
      ⟨spectrum.norm_eq_one_of_unitary C.mem_unitary w.property, hw⟩
    have hdiv : Complex.I * ((w:ℂ)+1) / ((w:ℂ)-1) = z :=
      (div_eq_iff (sub_ne_zero.mpr hw)).mpr (sub_eq_zero.mp h)
    have heq : ((cayleyInv w : ℝ):ℂ) = z := (cayleyInv_ofReal hcircle).trans hdiv
    have him := congrArg Complex.im heq
    exact hz (by simpa using him.symm)

def inverseDenominatorSymbol (z : ℂ) (hz : z.im ≠ 0) :
    C(spectrum ℂ C.unitaryOperator, ℂ) :=
  ⟨fun w => (C.denominatorSymbol z w)⁻¹,
    (C.denominatorSymbol z).continuous.inv₀ (C.denominatorSymbol_ne_zero z hz)⟩

def resolventSymbol (z : ℂ) (hz : z.im ≠ 0) :
    C(spectrum ℂ C.unitaryOperator, ℂ) :=
  (C.coordinateSymbol - 1) * C.inverseDenominatorSymbol z hz

theorem cfc_denominatorSymbol (z : ℂ) :
    cfcHom C.isStarNormal (C.denominatorSymbol z) =
      Complex.I • (C.unitaryOperator + 1) - z • (C.unitaryOperator - 1) := by
  simp only [denominatorSymbol, coordinateSymbol, map_sub, map_smul,
    map_add, map_one, cfcHom_id]

theorem denominator_mul_inverse (z : ℂ) (hz : z.im ≠ 0) :
    C.denominatorSymbol z * C.inverseDenominatorSymbol z hz = 1 := by
  ext w
  exact mul_inv_cancel₀ (C.denominatorSymbol_ne_zero z hz w)

theorem cfc_denominator_mul_inverse (z : ℂ) (hz : z.im ≠ 0) :
    (Complex.I • (C.unitaryOperator + 1) - z • (C.unitaryOperator - 1)) *
      cfcHom C.isStarNormal (C.inverseDenominatorSymbol z hz) = 1 := by
  rw [← C.cfc_denominatorSymbol, ← map_mul, C.denominator_mul_inverse, map_one]

/-- Actual bounded inverse candidate, whose range is visibly the unbounded
operator's domain through the checked Cayley recovery formula. -/
def resolventOperator (z : ℂ) (hz : z.im ≠ 0) : H →L[ℂ] H :=
  (C.unitaryOperator - 1) *
    cfcHom C.isStarNormal (C.inverseDenominatorSymbol z hz)

theorem cfc_resolventSymbol (z : ℂ) (hz : z.im ≠ 0) :
    cfcHom C.isStarNormal (C.resolventSymbol z hz) = C.resolventOperator z hz := by
  simp only [resolventSymbol, resolventOperator, coordinateSymbol,
    map_mul, map_sub, map_one, cfcHom_id]

theorem resolventOperator_mem_domain (z : ℂ) (hz : z.im ≠ 0) (ψ : H) :
    C.resolventOperator z hz ψ ∈ A.domain := by
  change C.resolventOperator z hz ψ ∈ (A.domain : Set H)
  rw [← C.difference_range]
  exact ⟨cfcHom C.isStarNormal (C.inverseDenominatorSymbol z hz) ψ, rfl⟩

theorem resolventOperator_rightInverse (z : ℂ) (hz : z.im ≠ 0) (ψ : H) :
    A ⟨C.resolventOperator z hz ψ, C.resolventOperator_mem_domain z hz ψ⟩ -
      z • C.resolventOperator z hz ψ = ψ := by
  let B := cfcHom C.isStarNormal (C.inverseDenominatorSymbol z hz)
  have hrec : A ⟨C.resolventOperator z hz ψ,
      C.resolventOperator_mem_domain z hz ψ⟩ =
      Complex.I • (C.unitaryOperator + 1) (B ψ) := C.recovery (B ψ) _
  rw [hrec]
  have h := congrArg (fun T : H →L[ℂ] H => T ψ) (C.cfc_denominator_mul_inverse z hz)
  exact h

/-- The rational-Cayley construction is the true two-sided unbounded
resolvent, rather than a merely formal Cauchy-transform expression. -/
theorem resolventOperator_isResolvent (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) : IsResolvent A z (C.resolventOperator z hz) := by
  obtain ⟨R, hR⟩ := mem_pmapResolventSet_of_im_ne_zero hA hz
  have heq : C.resolventOperator z hz = R := by
    ext ψ
    have h := hR.leftInverse
      ⟨C.resolventOperator z hz ψ, C.resolventOperator_mem_domain z hz ψ⟩
    rw [C.resolventOperator_rightInverse] at h
    exact h.symm
  rw [heq]
  exact hR

theorem real_resolvent_continuous (z : ℂ) (hz : z.im ≠ 0) :
    Continuous (fun t : ℝ => ((t:ℂ)-z)⁻¹) := by
  apply (Complex.continuous_ofReal.sub continuous_const).inv₀
  intro t heq
  have him := congrArg Complex.im (sub_eq_zero.mp heq)
  exact hz (by simpa using him.symm)

theorem resolventSymbol_eq_real_ae (z : ℂ) (hz : z.im ≠ 0) (ξ : H) :
    (fun w => C.resolventSymbol z hz w) =ᵐ[
        TauCeti.BorelCalculus.diagMeasure C.isStarNormal ξ]
      (fun w => (((C.realCoordinate w:ℝ):ℂ)-z)⁻¹) := by
  have hnot : ∀ᵐ (w : spectrum ℂ C.unitaryOperator)
      ∂(TauCeti.BorelCalculus.diagMeasure C.isStarNormal ξ),
      (w:ℂ) ≠ 1 := by
    simpa only [ae_iff, Classical.not_not] using C.cayley_atom_one_eq_zero ξ
  filter_upwards [hnot] with w hw
  have hcircle : (w:ℂ) ∈ unitCircleMinusOne :=
    ⟨spectrum.norm_eq_one_of_unitary C.mem_unitary w.property, hw⟩
  change ((w:ℂ)-1) * (C.denominatorSymbol z w)⁻¹ =
    (((cayleyInv w:ℝ):ℂ)-z)⁻¹
  rw [cayleyInv_ofReal hcircle]
  change ((w:ℂ)-1) * (Complex.I*((w:ℂ)+1)-z*((w:ℂ)-1))⁻¹ = _
  rw [div_sub' (sub_ne_zero.mpr hw), inv_div,
    mul_comm ((w:ℂ)-1) z, div_eq_mul_inv]

theorem realPVM_resolvent_integrable (z : ℂ) (hz : z.im ≠ 0) (ξ : H) :
    Integrable (fun t : ℝ => ((t:ℂ)-z)⁻¹) (C.realPVM.diag ξ) := by
  rw [C.realPVM_diag]
  apply (integrable_map_measure (real_resolvent_continuous z hz).aestronglyMeasurable
    C.realCoordinate_measurable.aemeasurable).mpr
  exact (TauCeti.BorelCalculus.integrable_of_continuous C.isStarNormal ξ
    (C.resolventSymbol z hz)).congr (C.resolventSymbol_eq_real_ae z hz ξ)

/-- The spectral resolvent formula for the actual unbounded operator.
It also identifies this real PVM with its ordinary operator meaning. -/
theorem integral_realPVM_resolvent (z : ℂ) (hz : z.im ≠ 0) (ξ : H) :
    ∫ t : ℝ, ((t:ℂ)-z)⁻¹ ∂C.realPVM.diag ξ =
      ⟪ξ, C.resolventOperator z hz ξ⟫_ℂ := by
  rw [C.realPVM_diag,
    integral_map C.realCoordinate_measurable.aemeasurable
      (real_resolvent_continuous z hz).aestronglyMeasurable]
  rw [← integral_congr_ae (C.resolventSymbol_eq_real_ae z hz ξ),
    TauCeti.BorelCalculus.integral_diagMeasure,
    C.cfc_resolventSymbol]

end ACInstability.Continuum.CayleyRealization
