/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Spectral.ContinuumCyclicity
public import ACInstability.Spectral.BandIntegral
public import ACInstability.Spectral.ProjectedIntegral

/-! Genuine maximal spectral type of the actual Weyl vector measures for
every bounded measurable real potential. This extends the project's proved
unit-cell argument by actual integral uniqueness, without a cell hypothesis.
The boundary-data and projection-separation proofs are reused from the
attributed project modules imported above. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped InnerProductSpace LinearPMap NNReal

namespace ACInstability.Continuum
open ACInstability.Spectral TauCeti.BorelCalculus

namespace CayleyRealization
variable {boundary : LeftBoundary} {V : BoundedRealPotential}
  (C : CayleyRealization (schrodinger boundary V))

theorem projection_eq_zero_of_kills_initial_band_vectors_measurable
    (S : Set ℝ) (hS : MeasurableSet S)
    (hinit : ∀ (R : ℝ) (hR : 0≤R),
      C.realPVM.proj S hS (C.bandEvaluationVector R hR 0)=0 ∧
      C.realPVM.proj S hS (C.bandDerivativeVector R hR 0)=0) :
    C.realPVM.proj S hS=0 := by
  apply C.projection_eq_zero_of_kills_bandEvaluationVectors S hS
  intro R hR x
  have hinitF : C.realPVM.proj S hS (C.bandEvaluationVectorReal R hR 0)=0 := by
    simpa only [bandEvaluationVectorReal,Real.toNNReal_zero] using (hinit R hR).1
  have hinitG : C.realPVM.proj S hS (C.bandDerivativeVectorReal R hR 0)=0 := by
    simpa only [bandDerivativeVectorReal,Real.toNNReal_zero] using (hinit R hR).2
  have hh := operator_kills_integral_of_commute
    (C.realPVM.proj S hS) (C.bandOperator R hR)
    (C.projection_mul_bandOperator S hS R hR) V
    (C.bandEvaluationVectorReal R hR) (C.bandDerivativeVectorReal R hR)
    (C.bandEvaluationVectorReal_continuous R hR).continuousOn
    (C.bandDerivativeVectorReal_continuous R hR).continuousOn
    (C.bandEvaluationVectorReal_integral R hR) (C.bandDerivativeVectorReal_integral R hR)
    hinitF hinitG (x:ℝ) x.property
  simpa only [bandEvaluationVectorReal,Real.toNNReal_coe] using hh.1

end CayleyRealization

theorem weylVectorMeasure_hasMaximalSpectralType_measurable (V : BoundedRealPotential) :
    HasMaximalSpectralType (weylCayley V).realPVM (weylVectorMeasure V) := by
  intro S hS
  constructor
  · intro hnull
    have hu := (pvm_diag_null_iff_projection_zero (weylCayley V).realPVM
      (weylSolution V Complex.I) S hS).mp hnull
    apply (weylCayley V).projection_eq_zero_of_kills_initial_band_vectors_measurable
      (boundary:=.dirichlet) (V:=V) S hS
    intro R hR
    have hb := (weylCayley V).projection_kills_bandBoundaryVector S hS R hR _ hu
    constructor
    · rw [dirichlet_bandEvaluationVector_zero,map_zero]
    · rw [dirichlet_bandDerivativeVector_zero,hb]
  · intro hzero
    apply (pvm_diag_null_iff_projection_zero (weylCayley V).realPVM
      (weylSolution V Complex.I) S hS).mpr
    rw [hzero,zero_apply]

theorem robinWeylVectorMeasure_hasMaximalSpectralType_measurable
    (V : BoundedRealPotential) (b : ℝ) :
    HasMaximalSpectralType (robinWeylCayley V b).realPVM (robinWeylVectorMeasure V b) := by
  intro S hS
  constructor
  · intro hnull
    have hu := (pvm_diag_null_iff_projection_zero (robinWeylCayley V b).realPVM
      (robinWeylSolution V b Complex.I) S hS).mp hnull
    apply (robinWeylCayley V b).projection_eq_zero_of_kills_initial_band_vectors_measurable
      (boundary:=.robin b) (V:=V) S hS
    intro R hR
    have hb := (robinWeylCayley V b).projection_kills_bandBoundaryVector S hS R hR _ hu
    constructor
    · rw [robin_bandEvaluationVector_zero,hb]
    · rw [robin_bandDerivativeVector_zero,ContinuousLinearMap.map_smul_of_tower,hb,smul_zero]
  · intro hzero
    apply (pvm_diag_null_iff_projection_zero (robinWeylCayley V b).realPVM
      (robinWeylSolution V b Complex.I) S hS).mpr
    rw [hzero,zero_apply]

theorem ae_schrodingerACSupport_iff_weylVectorMeasure_measurable
    (V : BoundedRealPotential) :
    ∀ᵐ E : ℝ ∂volume,
      E∈schrodingerACSupport .dirichlet V ↔ 0<(weylVectorMeasure V).rnDeriv volume E :=
  (maximalMeasure_hasMaximalSpectralType (weylCayley V).realPVM).ae_density_support_eq
    (weylVectorMeasure_hasMaximalSpectralType_measurable V)

theorem ae_schrodingerACSupport_iff_robinWeylVectorMeasure_measurable
    (V : BoundedRealPotential) (b : ℝ) :
    ∀ᵐ E : ℝ ∂volume,
      E∈schrodingerACSupport (.robin b) V ↔
        0<(robinWeylVectorMeasure V b).rnDeriv volume E :=
  (maximalMeasure_hasMaximalSpectralType (robinWeylCayley V b).realPVM).ae_density_support_eq
    (robinWeylVectorMeasure_hasMaximalSpectralType_measurable V b)
end ACInstability.Continuum
