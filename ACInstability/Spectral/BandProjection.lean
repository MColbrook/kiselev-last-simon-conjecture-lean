module
public import ACInstability.Spectral.UnboundedResolventAnalytic

/-! Bounded energy truncations of the genuine unbounded spectral operator.
Compact spectral projections map into the actual operator domain, with the
correct bounded self-adjoint action. This supplies domain regularity for the
continuum spectral evaluation argument, rather than assuming it. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped InnerProductSpace LinearPMap
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus
namespace ACInstability.Continuum.CayleyRealization
open TauCeti.BorelCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)

@[expose] def bandProjection (R : ℝ) : H →L[ℂ] H :=
  C.realPVM.proj (Icc (-R) R) measurableSet_Icc

@[expose] def bandSymbol (R : ℝ) (w : spectrum ℂ C.unitaryOperator) : ℂ :=
  (C.realCoordinate ⁻¹' Icc (-R) R).indicator (fun w => (C.realCoordinate w : ℂ)) w

theorem bandSymbol_norm_le (R : ℝ) (hR : 0 ≤ R) (w : spectrum ℂ C.unitaryOperator) :
    ‖C.bandSymbol R w‖ ≤ R := by
  by_cases hw : C.realCoordinate w ∈ Icc (-R) R
  · have hw' : w ∈ C.realCoordinate ⁻¹' Icc (-R) R := hw
    rw [bandSymbol, indicator_of_mem hw', Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hw
  · have hw' : w ∉ C.realCoordinate ⁻¹' Icc (-R) R := hw
    rw [bandSymbol, indicator_of_notMem hw', norm_zero]
    exact hR

theorem bandSymbol_isBddMeasurable (R : ℝ) (hR : 0 ≤ R) :
    IsBddMeasurable (C.bandSymbol R) :=
  ⟨(Complex.continuous_ofReal.measurable.comp C.realCoordinate_measurable).indicator
    (C.realCoordinate_measurable measurableSet_Icc), R, hR, C.bandSymbol_norm_le R hR⟩

@[expose] def bandOperator (R : ℝ) (hR : 0 ≤ R) : H →L[ℂ] H :=
  borelCalculus C.isStarNormal (C.bandSymbol_isBddMeasurable R hR)

theorem bandOperator_norm_le (R : ℝ) (hR : 0 ≤ R) : ‖C.bandOperator R hR‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  exact norm_borelCalculus_apply_le C.isStarNormal (C.bandSymbol_isBddMeasurable R hR)
    hR (C.bandSymbol_norm_le R hR)

theorem bandProjection_eq_borel (R : ℝ) : C.bandProjection R=
    borelCalculus C.isStarNormal
      (isBddMeasurable_indicator (C.realCoordinate_measurable (t := Icc (-R) R) measurableSet_Icc)) := rfl

theorem bandOperator_selfAdjoint (R : ℝ) (hR : 0 ≤ R) : IsSelfAdjoint (C.bandOperator R hR) := by
  let hd := C.bandSymbol_isBddMeasurable R hR
  have heq : borelCalculus C.isStarNormal hd.conj=borelCalculus C.isStarNormal hd := by
    apply borelCalculus_congr_ae
    intro ξ
    exact Filter.Eventually.of_forall fun w => by
      by_cases hw : C.realCoordinate w ∈ Icc (-R) R <;>
        simp [bandSymbol, hw]
  change star (borelCalculus C.isStarNormal hd)=borelCalculus C.isStarNormal hd
  rw [ContinuousLinearMap.star_eq_adjoint, ← borelCalculus_conj]
  exact heq

theorem resolvent_band_factor (R : ℝ) (hR : 0 ≤ R) :
    C.resolventOperator Complex.I (by simp) *
      (C.bandOperator R hR-Complex.I • C.bandProjection R)=C.bandProjection R := by
  let hp := isBddMeasurable_indicator (C.realCoordinate_measurable (t := Icc (-R) R) measurableSet_Icc)
  let hd := C.bandSymbol_isBddMeasurable R hR
  let hg := hd.add (hp.const_smul (-Complex.I))
  let hf := IsBddMeasurable.of_continuous (C.resolventSymbol Complex.I (by simp))
  have hRbc : C.resolventOperator Complex.I (by simp)=borelCalculus C.isStarNormal hf := by
    rw [borelCalculus_of_continuous, C.cfc_resolventSymbol]
  have hgbc : borelCalculus C.isStarNormal hg=
      C.bandOperator R hR-Complex.I • C.bandProjection R := by
    rw [borelCalculus_add C.isStarNormal hd (hp.const_smul (-Complex.I)),
      borelCalculus_const_smul C.isStarNormal (-Complex.I) hp, ← C.bandProjection_eq_borel]
    simp only [bandOperator, neg_smul, sub_eq_add_neg]
  rw [hRbc, ← hgbc, ← borelCalculus_mul, C.bandProjection_eq_borel]
  apply borelCalculus_congr_ae
  intro ξ
  filter_upwards [C.resolventSymbol_eq_real_ae Complex.I (by simp) ξ] with w hw
  change C.resolventSymbol Complex.I (by simp) w *
    (C.bandSymbol R w+(-Complex.I)*
      (C.realCoordinate ⁻¹' Icc (-R) R).indicator (fun _ => (1 : ℂ)) w)=
      (C.realCoordinate ⁻¹' Icc (-R) R).indicator (fun _ => (1 : ℂ)) w
  rw [hw]
  by_cases hb : C.realCoordinate w ∈ Icc (-R) R
  · have hb' : w ∈ C.realCoordinate ⁻¹' Icc (-R) R := hb
    simp only [bandSymbol, indicator_of_mem hb', mul_one]
    have hn : (C.realCoordinate w : ℂ)-Complex.I ≠ 0 := by
      intro he
      have hi := congrArg Complex.im he
      simp at hi
    simpa only [sub_eq_add_neg] using inv_mul_cancel₀ hn
  · simp [bandSymbol, hb]

theorem bandProjection_mem_domain (R : ℝ) (hR : 0 ≤ R) (u : H) :
    C.bandProjection R u ∈ A.domain := by
  have heq := congrArg (fun T : H →L[ℂ] H => T u) (C.resolvent_band_factor R hR)
  change C.resolventOperator Complex.I (by simp)
    ((C.bandOperator R hR-Complex.I • C.bandProjection R) u)=C.bandProjection R u at heq
  rw [← heq]
  exact C.resolventOperator_mem_domain _ _ _

theorem bandProjection_operator_action (R : ℝ) (hR : 0 ≤ R) (u : H) :
    A ⟨C.bandProjection R u, C.bandProjection_mem_domain R hR u⟩=C.bandOperator R hR u := by
  have heq := congrArg (fun T : H →L[ℂ] H => T u) (C.resolvent_band_factor R hR)
  change C.resolventOperator Complex.I (by simp)
    ((C.bandOperator R hR-Complex.I • C.bandProjection R) u)=C.bandProjection R u at heq
  have hrec := C.resolventOperator_rightInverse Complex.I (by simp)
    ((C.bandOperator R hR-Complex.I • C.bandProjection R) u)
  have hsub : (⟨C.resolventOperator Complex.I (by simp)
      ((C.bandOperator R hR-Complex.I • C.bandProjection R) u),
      C.resolventOperator_mem_domain Complex.I (by simp) _⟩ : A.domain)=
      ⟨C.bandProjection R u, C.bandProjection_mem_domain R hR u⟩ := Subtype.ext heq
  have hAval := congrArg (fun x : A.domain => A x) hsub
  rw [hAval, heq] at hrec
  change A ⟨C.bandProjection R u, _⟩-Complex.I • C.bandProjection R u=
    C.bandOperator R hR u-Complex.I • C.bandProjection R u at hrec
  exact (sub_left_inj).mp hrec

@[expose] def bandProjectionToDomain (R : ℝ) (hR : 0 ≤ R) : H →ₗ[ℂ] A.domain :=
  (C.bandProjection R).toLinearMap.codRestrict A.domain (C.bandProjection_mem_domain R hR)

theorem bandProjection_norm_apply_le (R : ℝ) (u : H) : ‖C.bandProjection R u‖ ≤ ‖u‖ :=
  C.realPVM.norm_proj_apply_le _ _ u

theorem bandProjection_selfAdjoint (R : ℝ) : IsSelfAdjoint (C.bandProjection R) :=
  C.realPVM.isSelfAdjoint_proj _ _

theorem bandProjection_idempotent (R : ℝ) : C.bandProjection R*C.bandProjection R=C.bandProjection R :=
  C.realPVM.proj_idem _ _

theorem bandProjection_mul_bandOperator (R : ℝ) (hR : 0 ≤ R) :
    C.bandProjection R*C.bandOperator R hR=C.bandOperator R hR := by
  let hp := isBddMeasurable_indicator (C.realCoordinate_measurable (t := Icc (-R) R) measurableSet_Icc)
  let hd := C.bandSymbol_isBddMeasurable R hR
  rw [C.bandProjection_eq_borel, bandOperator, ← borelCalculus_mul C.isStarNormal hp hd]
  apply borelCalculus_congr_ae C.isStarNormal (hp.mul hd) hd
  intro ξ
  exact Filter.Eventually.of_forall fun w => by
    by_cases hw : w ∈ C.realCoordinate ⁻¹' Icc (-R) R <;> simp [bandSymbol, hw]

theorem bandOperator_mul_bandProjection (R : ℝ) (hR : 0 ≤ R) :
    C.bandOperator R hR*C.bandProjection R=C.bandOperator R hR := by
  let hp := isBddMeasurable_indicator (C.realCoordinate_measurable (t := Icc (-R) R) measurableSet_Icc)
  let hd := C.bandSymbol_isBddMeasurable R hR
  have hc : C.bandOperator R hR*C.bandProjection R=C.bandProjection R*C.bandOperator R hR := by
    rw [bandOperator, C.bandProjection_eq_borel]
    exact borelCalculus_comm C.isStarNormal hd hp
  rw [hc, C.bandProjection_mul_bandOperator R hR]

end ACInstability.Continuum.CayleyRealization
