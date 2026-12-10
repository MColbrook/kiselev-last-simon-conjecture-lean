module
public import ACInstability.Spectral.BorelMoments
public import ACInstability.Spectral.ContinuumBoundaryVectors
public import Mathlib.Topology.Order.Compact

/-! Bounded multipliers on compact real spectral bands, and the exact
`(1+E²)` weighted moment for genuine boundary Riesz vectors. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Continuum.CayleyRealization
open TauCeti.BorelCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)

@[expose] def bandMultiplierSymbol (R : ℝ) (f : ℝ → ℂ)
    (w : spectrum ℂ C.unitaryOperator) : ℂ :=
  (C.realCoordinate ⁻¹' Icc (-R) R).indicator (fun w => f (C.realCoordinate w)) w

theorem bandMultiplierSymbol_bdd (R : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    IsBddMeasurable (C.bandMultiplierSymbol R f) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hf.norm.continuousOn
  refine ⟨(hf.measurable.comp C.realCoordinate_measurable).indicator
    (C.realCoordinate_measurable measurableSet_Icc), max M 0, le_max_right _ _, ?_⟩
  intro w
  by_cases hw : w ∈ C.realCoordinate ⁻¹' Icc (-R) R
  · rw [bandMultiplierSymbol, indicator_of_mem hw]
    exact (hM (mem_image_of_mem _ hw)).trans (le_max_left _ _)
  · rw [bandMultiplierSymbol, indicator_of_notMem hw, norm_zero]
    exact le_max_right _ _

@[expose] def bandMultiplier (R : ℝ) (f : ℝ → ℂ) (hf : Continuous f) : H →L[ℂ] H :=
  borelCalculus C.isStarNormal (C.bandMultiplierSymbol_bdd R f hf)

theorem bandOperator_sub_eq_borel (R : ℝ) (hR : 0 ≤ R) :
    C.bandOperator R hR-Complex.I • C.bandProjection R=
      borelCalculus C.isStarNormal
        ((C.bandSymbol_isBddMeasurable R hR).add
          ((isBddMeasurable_indicator (C.realCoordinate_measurable
            (t := Icc (-R) R) measurableSet_Icc)).const_smul (-Complex.I))) := by
  let hp := isBddMeasurable_indicator (C.realCoordinate_measurable
    (t := Icc (-R) R) measurableSet_Icc)
  let hd := C.bandSymbol_isBddMeasurable R hR
  rw [borelCalculus_add C.isStarNormal hd (hp.const_smul (-Complex.I)),
    borelCalculus_const_smul C.isStarNormal (-Complex.I) hp, ← C.bandProjection_eq_borel]
  simp only [bandOperator, neg_smul, sub_eq_add_neg]

theorem bandMultiplier_mul_boundaryOperator (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℂ) (hf : Continuous f) :
    C.bandMultiplier R f hf*(C.bandOperator R hR-Complex.I • C.bandProjection R)=
      C.bandMultiplier R (fun t => ((t : ℂ)-Complex.I)*f t)
        ((Complex.continuous_ofReal.sub continuous_const).mul hf) := by
  rw [C.bandOperator_sub_eq_borel R hR, bandMultiplier, bandMultiplier,
    ← borelCalculus_mul]
  apply borelCalculus_congr_ae
  intro ξ
  exact Filter.Eventually.of_forall fun w => by
    by_cases hw : w ∈ C.realCoordinate ⁻¹' Icc (-R) R
    · simp only [bandMultiplierSymbol, bandSymbol, indicator_of_mem hw, mul_one]
      ring
    · simp [bandMultiplierSymbol, bandSymbol, hw]

theorem bandBoundaryVector_weighted_moment (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℂ) (hf : Continuous f) (u : H) :
    ∫ t : ℝ, (Icc (-R) R).indicator (fun t => (1+t^2)*‖f t‖^2) t ∂C.realPVM.diag u=
      ‖C.bandMultiplier R f hf (C.bandBoundaryVector R hR u)‖^2 := by
  have hg : Continuous (fun t : ℝ => ((t : ℂ)-Complex.I)*f t) :=
    (Complex.continuous_ofReal.sub continuous_const).mul hf
  have heq := congrArg (fun T : H →L[ℂ] H => T u)
    (C.bandMultiplier_mul_boundaryOperator R hR f hf)
  change C.bandMultiplier R f hf (C.bandBoundaryVector R hR u)=
    C.bandMultiplier R (fun t => ((t : ℂ)-Complex.I)*f t) hg u at heq
  rw [heq]
  let g : ℝ → ℂ := (Icc (-R) R).indicator (fun t => ((t : ℂ)-Complex.I)*f t)
  have hgm : Measurable g := hg.measurable.indicator measurableSet_Icc
  have hgb : IsBddMeasurable (fun w : spectrum ℂ C.unitaryOperator => g (C.realCoordinate w)) :=
    C.bandMultiplierSymbol_bdd R _ hg
  have hm := C.realPVM_norm_sq_moment g hgm hgb u
  change ∫ t, ‖g t‖^2 ∂C.realPVM.diag u=
    ‖C.bandMultiplier R (fun t => ((t : ℂ)-Complex.I)*f t) hg u‖^2 at hm
  rw [← hm]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    by_cases ht : t ∈ Icc (-R) R
    · simp only [g, indicator_of_mem ht, norm_mul, mul_pow,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.ofReal_re, Complex.I_re, sub_zero, Complex.sub_im,
        Complex.ofReal_im, Complex.I_im]
      ring
    · simp [g, ht]

end ACInstability.Continuum.CayleyRealization
