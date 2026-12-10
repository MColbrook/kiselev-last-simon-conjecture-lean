module
public import ACInstability.Continuum.BandEvaluation
public import ACInstability.Spectral.ContinuumBoundaryVectors

/-! Actual boundary data for the spectral-band evaluation Riesz vectors. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
namespace ACInstability.Continuum

theorem dirichlet_bandEvaluationVector_zero
    (V : BoundedRealPotential) (R : ℝ) (hR : 0 ≤ R) :
    (weylCayley V).bandEvaluationVector (boundary := .dirichlet) (V := V) R hR 0=0 := by
  apply ext_inner_right ℂ
  intro f
  rw [(weylCayley V).bandEvaluationVector_inner (boundary := .dirichlet) (V := V),inner_zero_left]
  change traceAt 0 (h2ToH1 (dirichletBandH2 V R hR f))=0
  rw [traceAt_zero]
  exact dirichletBandH2_trace V R hR f

theorem dirichlet_bandDerivativeVector_zero
    (V : BoundedRealPotential) (R : ℝ) (hR : 0 ≤ R) :
    (weylCayley V).bandDerivativeVector (boundary := .dirichlet) (V := V) R hR 0=
      (weylCayley V).bandBoundaryVector R hR (weylSolution V Complex.I) := by
  apply ext_inner_right ℂ
  intro f
  rw [(weylCayley V).bandDerivativeVector_inner (boundary := .dirichlet) (V := V)]
  change traceAt 0 (h2FirstDerivative (dirichletBandH2 V R hR f))=_
  rw [traceAt_zero]
  exact dirichletBandH2_derivativeTrace V R hR f

theorem robin_bandEvaluationVector_zero
    (V : BoundedRealPotential) (b R : ℝ) (hR : 0 ≤ R) :
    (robinWeylCayley V b).bandEvaluationVector (boundary := .robin b) (V := V) R hR 0=
      (robinWeylCayley V b).bandBoundaryVector R hR (robinWeylSolution V b Complex.I) := by
  apply ext_inner_right ℂ
  intro f
  rw [(robinWeylCayley V b).bandEvaluationVector_inner (boundary := .robin b) (V := V)]
  change traceAt 0 (h2ToH1 (robinBandH2 V b R hR f))=_
  rw [traceAt_zero]
  exact robinBandH2_trace V b R hR f

theorem robin_bandDerivativeVector_zero
    (V : BoundedRealPotential) (b R : ℝ) (hR : 0 ≤ R) :
    (robinWeylCayley V b).bandDerivativeVector (boundary := .robin b) (V := V) R hR 0=
      b • (robinWeylCayley V b).bandBoundaryVector R hR (robinWeylSolution V b Complex.I) := by
  apply ext_inner_right ℂ
  intro f
  rw [(robinWeylCayley V b).bandDerivativeVector_inner (boundary := .robin b) (V := V)]
  change traceAt 0 (h2FirstDerivative (robinBandH2 V b R hR f))=
    inner ℂ ((b : ℂ) • (robinWeylCayley V b).bandBoundaryVector R hR
      (robinWeylSolution V b Complex.I)) f
  rw [traceAt_zero,inner_smul_left,Complex.conj_ofReal]
  change derivativeTrace (robinBandH2 V b R hR f)=_
  rw [robinBandH2_boundary,robinBandH2_trace]

end ACInstability.Continuum
