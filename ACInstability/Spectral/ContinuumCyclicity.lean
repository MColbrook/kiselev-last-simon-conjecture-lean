/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Spectral.BandSeparation
public import ACInstability.Spectral.BandRieszODE
public import ACInstability.Spectral.BandInitialVectors
public import ACInstability.Spectral.ProjectedODE
public import ACInstability.Spectral.ContinuumScalar

/-! The genuine Dirichlet and Robin Weyl vectors have maximal spectral type
for bounded real step potentials. The proof uses the actual Riesz-vector
ODE and its actual boundary data, not a supplied cyclicity assumption. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap NNReal

namespace ACInstability.Continuum
open ACInstability.Spectral TauCeti.BorelCalculus

namespace CayleyRealization

section General
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)

theorem projection_mul_borelCalculus (S : Set ℝ) (hS : MeasurableSet S)
    (f : spectrum ℂ C.unitaryOperator → ℂ) (hf : IsBddMeasurable f) :
    C.realPVM.proj S hS*borelCalculus C.isStarNormal hf=
      borelCalculus C.isStarNormal hf*C.realPVM.proj S hS := by
  change borelCalculus C.isStarNormal
      (isBddMeasurable_indicator (C.realCoordinate_measurable hS))*
        borelCalculus C.isStarNormal hf=
    borelCalculus C.isStarNormal hf*borelCalculus C.isStarNormal
      (isBddMeasurable_indicator (C.realCoordinate_measurable hS))
  rw [← borelCalculus_mul,← borelCalculus_mul]
  apply borelCalculus_congr_ae
  intro ξ
  exact Filter.Eventually.of_forall fun w => mul_comm _ _

theorem projection_mul_bandOperator (S : Set ℝ) (hS : MeasurableSet S)
    (R : ℝ) (hR : 0 ≤ R) :
    C.realPVM.proj S hS*C.bandOperator R hR=
      C.bandOperator R hR*C.realPVM.proj S hS :=
  C.projection_mul_borelCalculus S hS (C.bandSymbol R) (C.bandSymbol_isBddMeasurable R hR)

theorem projection_mul_bandProjection (S : Set ℝ) (hS : MeasurableSet S) (R : ℝ) :
    C.realPVM.proj S hS*C.bandProjection R=
      C.bandProjection R*C.realPVM.proj S hS := by
  change C.realPVM.proj S hS*C.realPVM.proj (Icc (-R) R) measurableSet_Icc=
    C.realPVM.proj (Icc (-R) R) measurableSet_Icc*C.realPVM.proj S hS
  rw [C.realPVM.proj_inter,C.realPVM.proj_inter]
  exact C.realPVM.proj_congr (inter_comm S (Icc (-R) R)) _ _

theorem projection_kills_bandBoundaryVector (S : Set ℝ) (hS : MeasurableSet S)
    (R : ℝ) (hR : 0 ≤ R) (u : H) (hu : C.realPVM.proj S hS u=0) :
    C.realPVM.proj S hS (C.bandBoundaryVector R hR u)=0 := by
  have hB := congrArg (fun T : H →L[ℂ] H => T u)
    (C.projection_mul_bandOperator S hS R hR)
  have hP := congrArg (fun T : H →L[ℂ] H => T u)
    (C.projection_mul_bandProjection S hS R)
  change C.realPVM.proj S hS (C.bandOperator R hR u)=
    C.bandOperator R hR (C.realPVM.proj S hS u) at hB
  change C.realPVM.proj S hS (C.bandProjection R u)=
    C.bandProjection R (C.realPVM.proj S hS u) at hP
  rw [hu,map_zero] at hB hP
  simp only [bandBoundaryVector,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,map_sub,map_smul,hB,hP,smul_zero,sub_self]

end General

section Concrete
variable {boundary : LeftBoundary} {V : BoundedRealPotential}
  (C : CayleyRealization (schrodinger boundary V))

theorem projection_eq_zero_of_kills_initial_band_vectors
    (v : ℕ → ℝ)
    (hV : ∀ n : ℕ, ∀ t ∈ Ioo (n:ℝ) (n+1), V t=v n)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hinit : ∀ (R : ℝ) (hR : 0 ≤ R),
      C.realPVM.proj S hS (C.bandEvaluationVector R hR 0)=0 ∧
      C.realPVM.proj S hS (C.bandDerivativeVector R hR 0)=0) :
    C.realPVM.proj S hS=0 := by
  apply C.projection_eq_zero_of_kills_bandEvaluationVectors S hS
  intro R hR x
  have hF (n : ℕ) (s : ℝ) (hs : s ∈ Ioo (n:ℝ) (n+1)) :
      HasDerivAt (C.bandEvaluationVectorReal R hR) (C.bandDerivativeVectorReal R hR s) s :=
    C.bandEvaluationVectorReal_hasDerivAt R hR s ((Nat.cast_nonneg n).trans_lt hs.1)
  have hG (n : ℕ) (s : ℝ) (hs : s ∈ Ioo (n:ℝ) (n+1)) :
      HasDerivAt (C.bandDerivativeVectorReal R hR)
        (v n • C.bandEvaluationVectorReal R hR s-
          C.bandOperator R hR (C.bandEvaluationVectorReal R hR s)) s :=
    C.bandDerivativeVectorReal_hasDerivAt_on_cell R hR
      ⟨n,Nat.cast_nonneg n⟩ ⟨(n:ℝ)+1,by positivity⟩ (v n) (hV n) s hs
  have hinitF : C.realPVM.proj S hS (C.bandEvaluationVectorReal R hR 0)=0 := by
    simpa only [bandEvaluationVectorReal,Real.toNNReal_zero] using (hinit R hR).1
  have hinitG : C.realPVM.proj S hS (C.bandDerivativeVectorReal R hR 0)=0 := by
    simpa only [bandDerivativeVectorReal,Real.toNNReal_zero] using (hinit R hR).2
  have hh := operator_kills_ode_of_commute (C.realPVM.proj S hS) (C.bandOperator R hR)
    (C.projection_mul_bandOperator S hS R hR) v
    (C.bandEvaluationVectorReal R hR) (C.bandDerivativeVectorReal R hR)
    (C.bandEvaluationVectorReal_continuous R hR).continuousOn
    (C.bandDerivativeVectorReal_continuous R hR).continuousOn hF hG
    hinitF hinitG (x:ℝ) x.property
  simpa only [bandEvaluationVectorReal,Real.toNNReal_coe] using hh.1

end Concrete

end CayleyRealization

theorem weylVectorMeasure_hasMaximalSpectralType
    (V : BoundedRealPotential) (v : ℕ → ℝ)
    (hV : ∀ n : ℕ, ∀ t ∈ Ioo (n:ℝ) (n+1), V t=v n) :
    HasMaximalSpectralType (weylCayley V).realPVM (weylVectorMeasure V) := by
  intro S hS
  constructor
  · intro hnull
    have hu := (pvm_diag_null_iff_projection_zero (weylCayley V).realPVM
      (weylSolution V Complex.I) S hS).mp hnull
    apply (weylCayley V).projection_eq_zero_of_kills_initial_band_vectors
      (boundary:=.dirichlet) (V:=V) v hV S hS
    intro R hR
    have hb := (weylCayley V).projection_kills_bandBoundaryVector S hS R hR _ hu
    constructor
    · rw [dirichlet_bandEvaluationVector_zero,map_zero]
    · rw [dirichlet_bandDerivativeVector_zero,hb]
  · intro hzero
    apply (pvm_diag_null_iff_projection_zero (weylCayley V).realPVM
      (weylSolution V Complex.I) S hS).mpr
    rw [hzero,zero_apply]

theorem robinWeylVectorMeasure_hasMaximalSpectralType
    (V : BoundedRealPotential) (b : ℝ) (v : ℕ → ℝ)
    (hV : ∀ n : ℕ, ∀ t ∈ Ioo (n:ℝ) (n+1), V t=v n) :
    HasMaximalSpectralType (robinWeylCayley V b).realPVM (robinWeylVectorMeasure V b) := by
  intro S hS
  constructor
  · intro hnull
    have hu := (pvm_diag_null_iff_projection_zero (robinWeylCayley V b).realPVM
      (robinWeylSolution V b Complex.I) S hS).mp hnull
    apply (robinWeylCayley V b).projection_eq_zero_of_kills_initial_band_vectors
      (boundary:=.robin b) (V:=V) v hV S hS
    intro R hR
    have hb := (robinWeylCayley V b).projection_kills_bandBoundaryVector S hS R hR _ hu
    constructor
    · rw [robin_bandEvaluationVector_zero,hb]
    · rw [robin_bandDerivativeVector_zero,ContinuousLinearMap.map_smul_of_tower,hb,smul_zero]
  · intro hzero
    apply (pvm_diag_null_iff_projection_zero (robinWeylCayley V b).realPVM
      (robinWeylSolution V b Complex.I) S hS).mpr
    rw [hzero,zero_apply]

theorem ae_schrodingerACSupport_iff_weylVectorMeasure
    (V : BoundedRealPotential) (v : ℕ → ℝ)
    (hV : ∀ n : ℕ, ∀ t ∈ Ioo (n:ℝ) (n+1), V t=v n) :
    ∀ᵐ E : ℝ ∂volume,
      E ∈ schrodingerACSupport .dirichlet V ↔ 0 < (weylVectorMeasure V).rnDeriv volume E := by
  exact (maximalMeasure_hasMaximalSpectralType (weylCayley V).realPVM).ae_density_support_eq
    (weylVectorMeasure_hasMaximalSpectralType V v hV)

theorem ae_schrodingerACSupport_iff_robinWeylVectorMeasure
    (V : BoundedRealPotential) (b : ℝ) (v : ℕ → ℝ)
    (hV : ∀ n : ℕ, ∀ t ∈ Ioo (n:ℝ) (n+1), V t=v n) :
    ∀ᵐ E : ℝ ∂volume,
      E ∈ schrodingerACSupport (.robin b) V ↔ 0 < (robinWeylVectorMeasure V b).rnDeriv volume E := by
  exact (maximalMeasure_hasMaximalSpectralType (robinWeylCayley V b).realPVM).ae_density_support_eq
    (robinWeylVectorMeasure_hasMaximalSpectralType V b v hV)

end ACInstability.Continuum
