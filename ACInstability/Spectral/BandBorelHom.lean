module
public import ACInstability.Spectral.BandMultipliers

/-! A genuine continuous unital Borel algebra homomorphism on a compact
energy band. The spectral coordinate is set to zero outside the band. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Continuum.CayleyRealization
open TauCeti.BorelCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)

@[expose] def bandEnergy (R : ℝ) (w : spectrum ℂ C.unitaryOperator) : ℝ :=
  (C.realCoordinate ⁻¹' Icc (-R) R).indicator C.realCoordinate w

theorem bandEnergy_mem (R : ℝ) (hR : 0 ≤ R) (w : spectrum ℂ C.unitaryOperator) :
    C.bandEnergy R w ∈ Icc (-R) R := by
  by_cases hw : w ∈ C.realCoordinate ⁻¹' Icc (-R) R
  · have hw' : C.realCoordinate w ∈ Icc (-R) R := hw
    simpa only [bandEnergy, indicator_of_mem hw] using hw'
  · simp only [bandEnergy, indicator_of_notMem hw, mem_Icc]
    constructor <;> linarith

@[expose] def bandPoint (R : ℝ) (hR : 0 ≤ R) (w : spectrum ℂ C.unitaryOperator) :
    Icc (-R) R := ⟨C.bandEnergy R w,C.bandEnergy_mem R hR w⟩

theorem bandPoint_measurable (R : ℝ) (hR : 0 ≤ R) : Measurable (C.bandPoint R hR) :=
  (C.realCoordinate_measurable.indicator
    (C.realCoordinate_measurable measurableSet_Icc)).subtype_mk

theorem bandContinuousSymbol_bdd (R : ℝ) (hR : 0 ≤ R) (f : C(Icc (-R) R, ℂ)) :
    IsBddMeasurable (fun w : spectrum ℂ C.unitaryOperator => f (C.bandPoint R hR w)) :=
  ⟨f.continuous.measurable.comp (C.bandPoint_measurable R hR), ‖f‖, norm_nonneg _,
    fun w => ContinuousMap.norm_coe_le_norm f (C.bandPoint R hR w)⟩

@[expose] def bandBorelHom (R : ℝ) (hR : 0 ≤ R) :
    C(Icc (-R) R, ℂ) →ₐ[ℂ] (H →L[ℂ] H) where
  toFun f := borelCalculus C.isStarNormal (C.bandContinuousSymbol_bdd R hR f)
  map_one' := borelCalculus_one C.isStarNormal _
  map_mul' f g := borelCalculus_mul C.isStarNormal _ _
  map_zero' := borelCalculus_zero C.isStarNormal _
  map_add' f g := borelCalculus_add C.isStarNormal _ _
  commutes' c := by
    change borelCalculus C.isStarNormal (C.bandContinuousSymbol_bdd R hR
      (algebraMap ℂ C(Icc (-R) R, ℂ) c))=c • (1 : H →L[ℂ] H)
    have h := borelCalculus_const_smul C.isStarNormal c
      (C.bandContinuousSymbol_bdd R hR 1)
    rw [borelCalculus_one] at h
    refine Eq.trans ?_ h
    apply borelCalculus_congr_ae
    intro ξ
    exact Filter.Eventually.of_forall fun w => by
      change c=c*1
      exact (mul_one c).symm

theorem bandBorelHom_norm_le (R : ℝ) (hR : 0 ≤ R) (f : C(Icc (-R) R, ℂ)) :
    ‖C.bandBorelHom R hR f‖ ≤ ‖f‖ := by
  change ‖borelCalculus C.isStarNormal (C.bandContinuousSymbol_bdd R hR f)‖ ≤ ‖f‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact norm_borelCalculus_apply_le C.isStarNormal (C.bandContinuousSymbol_bdd R hR f)
    (norm_nonneg _) (fun w => ContinuousMap.norm_coe_le_norm f (C.bandPoint R hR w))

theorem bandBorelHom_continuous (R : ℝ) (hR : 0 ≤ R) : Continuous (C.bandBorelHom R hR) := by
  exact ((C.bandBorelHom R hR).toLinearMap.mkContinuous 1
    (fun f => by
      change ‖C.bandBorelHom R hR f‖ ≤ 1*‖f‖
      simpa only [one_mul] using C.bandBorelHom_norm_le R hR f)).continuous

@[expose] def bandEnergyCoordinate (R : ℝ) : C(Icc (-R) R, ℂ) :=
  ⟨fun t => ((t : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩

theorem bandBorelHom_coordinate (R : ℝ) (hR : 0 ≤ R) :
    C.bandBorelHom R hR (bandEnergyCoordinate R)=C.bandOperator R hR := by
  change borelCalculus C.isStarNormal (C.bandContinuousSymbol_bdd R hR (bandEnergyCoordinate R))=
    borelCalculus C.isStarNormal (C.bandSymbol_isBddMeasurable R hR)
  apply borelCalculus_congr_ae
  intro ξ
  exact Filter.Eventually.of_forall fun w => by
    by_cases hw : w ∈ C.realCoordinate ⁻¹' Icc (-R) R <;>
      simp [bandEnergyCoordinate, bandPoint, bandEnergy, bandSymbol, hw]

theorem bandBorelHom_mul_boundaryOperator (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℂ) (hf : Continuous f) :
    C.bandBorelHom R hR ⟨fun t => f t,hf.comp continuous_subtype_val⟩*
      (C.bandOperator R hR-Complex.I • C.bandProjection R)=
      C.bandMultiplier R f hf*(C.bandOperator R hR-Complex.I • C.bandProjection R) := by
  rw [C.bandOperator_sub_eq_borel R hR]
  change borelCalculus C.isStarNormal _*borelCalculus C.isStarNormal _=
    borelCalculus C.isStarNormal _*borelCalculus C.isStarNormal _
  rw [← borelCalculus_mul, ← borelCalculus_mul]
  apply borelCalculus_congr_ae
  intro ξ
  exact Filter.Eventually.of_forall fun w => by
    by_cases hw : w ∈ C.realCoordinate ⁻¹' Icc (-R) R
    · simp [bandPoint,bandEnergy,bandMultiplierSymbol,hw]
    · simp [bandSymbol,bandMultiplierSymbol,hw]

theorem bandBorelHom_apply_bandBoundaryVector (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℂ) (hf : Continuous f) (u : H) :
    C.bandBorelHom R hR ⟨fun t => f t,hf.comp continuous_subtype_val⟩
      (C.bandBoundaryVector R hR u)=
      C.bandMultiplier R f hf (C.bandBoundaryVector R hR u) :=
  congrArg (fun T : H →L[ℂ] H => T u) (C.bandBorelHom_mul_boundaryOperator R hR f hf)

end ACInstability.Continuum.CayleyRealization
