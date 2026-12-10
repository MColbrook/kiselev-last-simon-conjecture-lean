module
public import ACInstability.Spectral.ContinuumRobinWeyl
public import ACInstability.Spectral.BandProjection

/-! Boundary Riesz vectors on compact spectral bands. These identities follow
from the actual second Green identity and the proved differential expression;
no cyclicity or spectral-expansion hypothesis is assumed. The complex inner
product is conjugate linear in its first argument. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Continuum

namespace CayleyRealization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)

@[expose] def bandBoundaryVector (R : ℝ) (hR : 0 ≤ R) (u : H) : H :=
  (C.bandOperator R hR-Complex.I • C.bandProjection R) u

theorem bandBoundaryVector_inner (R : ℝ) (hR : 0 ≤ R) (u f : H) :
    inner ℂ (C.bandBoundaryVector R hR u) f=
      inner ℂ u (C.bandOperator R hR f)+Complex.I*inner ℂ u (C.bandProjection R f) := by
  change inner ℂ (C.bandOperator R hR u-Complex.I • C.bandProjection R u) f=_
  have hB := (C.bandOperator_selfAdjoint R hR).isSymmetric u f
  have hP := (C.bandProjection_selfAdjoint R).isSymmetric u f
  change inner ℂ (C.bandOperator R hR u) f=inner ℂ u (C.bandOperator R hR f) at hB
  change inner ℂ (C.bandProjection R u) f=inner ℂ u (C.bandProjection R f) at hP
  rw [inner_sub_left, inner_smul_left, Complex.conj_I, hB, hP]
  ring

end CayleyRealization

@[expose] def dirichletBandH2 (V : BoundedRealPotential) (R : ℝ) (hR : 0 ≤ R)
    (f : HalfLineL2) : sobolevH2 :=
  schrodingerToH2 .dirichlet V ((weylCayley V).bandProjectionToDomain R hR f)

theorem dirichletBandH2_trace (V : BoundedRealPotential) (R : ℝ) (hR : 0 ≤ R)
    (f : HalfLineL2) : traceH2 (dirichletBandH2 V R hR f)=0 :=
  (mem_dirichletSchrodinger_iff_trace V _).mp
    ((weylCayley V).bandProjection_mem_domain R hR f)

theorem dirichletBandH2_expression (V : BoundedRealPotential) (R : ℝ) (hR : 0 ≤ R)
    (f : HalfLineL2) : maximalExpression V (dirichletBandH2 V R hR f)=
      (weylCayley V).bandOperator R hR f := by
  rw [dirichletBandH2, ← schrodinger_eq_maximalExpression]
  exact (weylCayley V).bandProjection_operator_action R hR f

theorem dirichletBandH2_derivativeTrace (V : BoundedRealPotential) (R : ℝ) (hR : 0 ≤ R)
    (f : HalfLineL2) : derivativeTrace (dirichletBandH2 V R hR f)=
      inner ℂ ((weylCayley V).bandBoundaryVector R hR (weylSolution V Complex.I)) f := by
  have h := maximalExpression_green V (weylH2 V Complex.I (by simp))
    (dirichletBandH2 V R hR f)
  rw [weylH2_homogeneous, dirichletBandH2_expression, inner_smul_left,
    Complex.conj_I, weylH2_trace, dirichletBandH2_trace, map_one, one_mul, mul_zero,
    sub_zero] at h
  rw [(weylCayley V).bandBoundaryVector_inner]
  change derivativeTrace (dirichletBandH2 V R hR f)=
    inner ℂ (weylSolution V Complex.I) ((weylCayley V).bandOperator R hR f)+
      Complex.I*inner ℂ (weylSolution V Complex.I) ((weylCayley V).bandProjection R f)
  change inner ℂ (weylSolution V Complex.I) ((weylCayley V).bandOperator R hR f)-
    (-Complex.I)*inner ℂ (weylSolution V Complex.I) ((weylCayley V).bandProjection R f)=
      derivativeTrace (dirichletBandH2 V R hR f) at h
  linear_combination -h

@[expose] def robinBandH2 (V : BoundedRealPotential) (b R : ℝ) (hR : 0 ≤ R)
    (f : HalfLineL2) : sobolevH2 :=
  schrodingerToH2 (.robin b) V ((robinWeylCayley V b).bandProjectionToDomain R hR f)

theorem robinBandH2_boundary (V : BoundedRealPotential) (b R : ℝ) (hR : 0 ≤ R)
    (f : HalfLineL2) : derivativeTrace (robinBandH2 V b R hR f)=
      (b : ℂ)*traceH2 (robinBandH2 V b R hR f) :=
  (mem_robinSchrodinger_iff_trace b V _).mp
    ((robinWeylCayley V b).bandProjection_mem_domain R hR f)

theorem robinBandH2_expression (V : BoundedRealPotential) (b R : ℝ) (hR : 0 ≤ R)
    (f : HalfLineL2) : maximalExpression V (robinBandH2 V b R hR f)=
      (robinWeylCayley V b).bandOperator R hR f := by
  rw [robinBandH2, ← schrodinger_eq_maximalExpression]
  exact (robinWeylCayley V b).bandProjection_operator_action R hR f

theorem robinBandH2_trace (V : BoundedRealPotential) (b R : ℝ) (hR : 0 ≤ R)
    (f : HalfLineL2) : traceH2 (robinBandH2 V b R hR f)=
      inner ℂ ((robinWeylCayley V b).bandBoundaryVector R hR
        (robinWeylSolution V b Complex.I)) f := by
  have h := maximalExpression_green V (robinWeylH2 V b Complex.I (by simp))
    (robinBandH2 V b R hR f)
  rw [robinWeylH2_homogeneous, robinBandH2_expression, inner_smul_left,
    Complex.conj_I, robinWeylH2_trace, robinBandH2_boundary,
    robinWeylH2_derivativeTrace, map_sub, map_mul, map_one, Complex.conj_ofReal] at h
  rw [(robinWeylCayley V b).bandBoundaryVector_inner]
  change inner ℂ (robinWeylSolution V b Complex.I)
      ((robinWeylCayley V b).bandOperator R hR f)-
      (-Complex.I)*inner ℂ (robinWeylSolution V b Complex.I)
        ((robinWeylCayley V b).bandProjection R f)=
      (starRingEnd ℂ (robinWeylM V b Complex.I))*
        ((b : ℂ)*traceH2 (robinBandH2 V b R hR f))-
      ((b : ℂ)*(starRingEnd ℂ (robinWeylM V b Complex.I))-1)*
        traceH2 (robinBandH2 V b R hR f) at h
  linear_combination -h

end ACInstability.Continuum
