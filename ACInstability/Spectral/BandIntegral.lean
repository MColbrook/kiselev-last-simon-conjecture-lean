/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Spectral.BandRieszODE
public import ACInstability.Continuum.RepresentativeIntegral

/-! Actual operator and Riesz-vector integral equations on compact spectral
bands for every bounded measurable real potential. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped InnerProductSpace LinearPMap NNReal

namespace ACInstability.Continuum.CayleyRealization
open ACInstability.Spectral
variable {boundary : LeftBoundary} {V : BoundedRealPotential}
  (C : CayleyRealization (schrodinger boundary V))

theorem bandTraceCLMReal_integral (R : ℝ) (hR : 0≤R) (x : ℝ) (hx : 0≤x) :
    C.bandTraceCLMReal R hR x=C.bandTraceCLMReal R hR 0+
      ∫ s in (0:ℝ)..x, C.bandDerivativeCLMReal R hR s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (C.bandTraceCLMReal_continuous R hR).continuousOn
    (fun s hs => C.bandTraceCLMReal_hasDerivAt R hR s hs.1)
    ((C.bandDerivativeCLMReal_continuous R hR).intervalIntegrable 0 x)
  exact (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)

def bandSecondCLM (R : ℝ) (hR : 0≤R) (s : ℝ) : HalfLineL2→L[ℂ]ℂ :=
  (V s:ℂ) • C.bandTraceCLMReal R hR s-
    (C.bandTraceCLMReal R hR s).comp (C.bandOperator R hR)

theorem bandSecondCLM_intervalIntegrable (R : ℝ) (hR : 0≤R) (x : ℝ) (hx : 0≤x) :
    IntervalIntegrable (C.bandSecondCLM R hR) volume 0 x := by
  have hv := V.intervalIntegrable_complex 0 x le_rfl hx
  have hc : Continuous (fun s : ℝ =>
      (C.bandTraceCLMReal R hR s).comp (C.bandOperator R hR)) := by fun_prop
  exact (hv.smul_continuousOn (C.bandTraceCLMReal_continuous R hR).continuousOn).sub
    (hc.intervalIntegrable 0 x)

theorem bandDerivativeCLMReal_integral (R : ℝ) (hR : 0≤R) (x : ℝ) (hx : 0≤x) :
    C.bandDerivativeCLMReal R hR x=C.bandDerivativeCLMReal R hR 0+
      ∫ s in (0:ℝ)..x, C.bandSecondCLM R hR s := by
  ext f
  rw [add_apply,
    ContinuousLinearMap.intervalIntegral_apply (C.bandSecondCLM_intervalIntegrable R hR x hx)]
  let g : sobolevH1 := h2ToH1 (C.bandToH2 R hR (C.bandOperator R hR f))
  have hg : (g:HalfLineL2)=C.bandOperator R hR f := by
    exact congrArg (fun T : HalfLineL2→L[ℂ]HalfLineL2 => T f)
      (C.bandProjection_mul_bandOperator R hR)
  have heq : maximalExpression V (C.bandToH2 R hR f)=(g:HalfLineL2) := by
    rw [hg,C.bandToH2_expression]
  rw [C.bandDerivativeCLMReal_apply R hR x hx,
    C.bandDerivativeCLMReal_apply R hR 0 le_rfl,continuousRepresentative_zero]
  rw [maximalExpression_derivative_integral V (C.bandToH2 R hR f) g heq x hx]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hx] at hs
  change (V s:ℂ)*continuousRepresentative (h2ToH1 (C.bandToH2 R hR f)) s-
    continuousRepresentative g s=
    (V s:ℂ)*C.bandTraceCLMReal R hR s f-
      C.bandTraceCLMReal R hR s (C.bandOperator R hR f)
  rw [C.bandTraceCLMReal_apply R hR s hs.1,
    C.bandTraceCLMReal_apply R hR s hs.1]

theorem bandSecondCLM_riesz (R : ℝ) (hR : 0≤R) (s : ℝ) :
    rieszRealCLM (C.bandSecondCLM R hR s)=
      V s • C.bandEvaluationVectorReal R hR s-
        C.bandOperator R hR (C.bandEvaluationVectorReal R hR s) := by
  apply ext_inner_right ℂ
  intro f
  rw [rieszRealCLM_apply,InnerProductSpace.toDual_symm_apply,inner_sub_left]
  have hs := (C.bandOperator_selfAdjoint R hR).isSymmetric
    (C.bandEvaluationVectorReal R hR s) f
  change inner ℂ (C.bandOperator R hR (C.bandEvaluationVectorReal R hR s)) f=
    inner ℂ (C.bandEvaluationVectorReal R hR s) (C.bandOperator R hR f) at hs
  rw [hs]
  change (V s:ℂ)*C.bandTraceCLMReal R hR s f-
    C.bandTraceCLMReal R hR s (C.bandOperator R hR f)=
    inner ℂ ((V s:ℂ) • C.bandEvaluationVectorReal R hR s) f-
      inner ℂ (C.bandEvaluationVectorReal R hR s) (C.bandOperator R hR f)
  rw [inner_smul_left,Complex.conj_ofReal]
  rw [bandEvaluationVectorReal,C.bandEvaluationVector_inner,C.bandEvaluationVector_inner]
  rfl

theorem bandEvaluationVectorReal_integral (R : ℝ) (hR : 0≤R) (x : ℝ) (hx : 0≤x) :
    C.bandEvaluationVectorReal R hR x=C.bandEvaluationVectorReal R hR 0+
      ∫ s in (0:ℝ)..x, C.bandDerivativeVectorReal R hR s := by
  have h := congrArg (rieszRealCLM (H:=HalfLineL2))
    (C.bandTraceCLMReal_integral R hR x hx)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _
    ((C.bandDerivativeCLMReal_continuous R hR).intervalIntegrable 0 x)] at h
  exact h

theorem bandDerivativeVectorReal_integral (R : ℝ) (hR : 0≤R) (x : ℝ) (hx : 0≤x) :
    C.bandDerivativeVectorReal R hR x=C.bandDerivativeVectorReal R hR 0+
      ∫ s in (0:ℝ)..x,
        (V s • C.bandEvaluationVectorReal R hR s-
          C.bandOperator R hR (C.bandEvaluationVectorReal R hR s)) := by
  have h := congrArg (rieszRealCLM (H:=HalfLineL2))
    (C.bandDerivativeCLMReal_integral R hR x hx)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _
    (C.bandSecondCLM_intervalIntegrable R hR x hx)] at h
  change rieszRealCLM (C.bandDerivativeCLMReal R hR x)=
    rieszRealCLM (C.bandDerivativeCLMReal R hR 0)+_
  simpa only [bandSecondCLM_riesz] using h
end ACInstability.Continuum.CayleyRealization
