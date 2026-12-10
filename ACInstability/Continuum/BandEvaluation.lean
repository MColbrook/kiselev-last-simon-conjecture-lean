module

public import ACInstability.Continuum.H2Graph
public import ACInstability.Spectral.BandProjection
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Actual spatial evaluation of compact spectral projections of every
Dirichlet/Robin realization. The projections map into the genuine H²
domain; uniform graph estimates make every shifted trace a bounded linear
functional on L². -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped NNReal InnerProductSpace LinearPMap

namespace ACInstability.Continuum.CayleyRealization

variable {boundary : LeftBoundary} {V : BoundedRealPotential}
  (C : CayleyRealization (schrodinger boundary V))

def bandToH2 (R : ℝ) (hR : 0≤R) : HalfLineL2→ₗ[ℂ]sobolevH2 :=
  (schrodingerToH2 boundary V).comp (C.bandProjectionToDomain R hR)

@[simp] theorem bandToH2_coe (R : ℝ) (hR : 0≤R) (f : HalfLineL2) :
    (C.bandToH2 R hR f:HalfLineL2)=C.bandProjection R f := rfl

theorem bandToH2_norm_le (R : ℝ) (hR : 0≤R) (f : HalfLineL2) :
    ‖(C.bandToH2 R hR f:HalfLineL2)‖≤‖f‖ := C.bandProjection_norm_apply_le R f

theorem bandToH2_second_derivative (R : ℝ) (hR : 0≤R) (f : HalfLineL2) :
    h2SecondDerivative (C.bandToH2 R hR f)=
      V.operator (C.bandProjection R f)-C.bandOperator R hR f := by
  have h := schrodinger_eq_maximalExpression boundary V (C.bandProjectionToDomain R hR f)
  change schrodinger boundary V ⟨C.bandProjection R f,C.bandProjection_mem_domain R hR f⟩=
    -h2SecondDerivative (C.bandToH2 R hR f)+V.operator (C.bandProjection R f) at h
  rw [C.bandProjection_operator_action R hR f] at h
  rw [h]
  abel

theorem bandToH2_second_derivative_norm_le (R : ℝ) (hR : 0≤R) (f : HalfLineL2) :
    ‖h2SecondDerivative (C.bandToH2 R hR f)‖≤(R+(V.bound:ℝ))*‖f‖ := by
  rw [C.bandToH2_second_derivative R hR f]
  have hV : ‖V.operator (C.bandProjection R f)‖≤(V.bound:ℝ)*‖f‖ := by
    calc
      _ ≤ ‖V.operator‖*‖C.bandProjection R f‖ := V.operator.le_opNorm _
      _ ≤ (V.bound:ℝ)*‖f‖ := mul_le_mul V.norm_operator_le
        (C.bandProjection_norm_apply_le R f) (norm_nonneg _) V.bound.coe_nonneg
  have hA : ‖C.bandOperator R hR f‖≤R*‖f‖ :=
    ((C.bandOperator R hR).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (C.bandOperator_norm_le R hR) (norm_nonneg f))
  exact (norm_sub_le _ _).trans (by linarith)

theorem bandToH2_first_derivative_norm_le (R : ℝ) (hR : 0≤R) (f : HalfLineL2) :
    ‖(h2FirstDerivative (C.bandToH2 R hR f):HalfLineL2)‖≤2*(1+R+(V.bound:ℝ))*‖f‖ := by
  exact (norm_h2FirstDerivative_le_graph (C.bandToH2 R hR f)).trans
    (by linarith [C.bandToH2_norm_le R hR f,C.bandToH2_second_derivative_norm_le R hR f])

def bandTraceLinear (R : ℝ) (hR : 0≤R) (x : ℝ≥0) : HalfLineL2→ₗ[ℂ]ℂ :=
  (traceH2At x).comp (C.bandToH2 R hR)

def bandDerivativeTraceLinear (R : ℝ) (hR : 0≤R) (x : ℝ≥0) : HalfLineL2→ₗ[ℂ]ℂ :=
  (derivativeTraceAt x).comp (C.bandToH2 R hR)

theorem bandTraceLinear_norm_le (R : ℝ) (hR : 0≤R) (x : ℝ≥0) (f : HalfLineL2) :
    ‖C.bandTraceLinear R hR x f‖≤‖boundaryLift‖*(3+2*(R+(V.bound:ℝ)))*‖f‖ := by
  change ‖traceH2At x (C.bandToH2 R hR f)‖≤_
  calc
    _ ≤ ‖boundaryLift‖*(3*‖(C.bandToH2 R hR f:HalfLineL2)‖+
        2*‖h2SecondDerivative (C.bandToH2 R hR f)‖) := norm_traceH2At_le_graph _ _
    _ ≤ ‖boundaryLift‖*(3*‖f‖+2*((R+(V.bound:ℝ))*‖f‖)) :=
      mul_le_mul_of_nonneg_left
        (by linarith [C.bandToH2_norm_le R hR f,C.bandToH2_second_derivative_norm_le R hR f])
        (norm_nonneg boundaryLift)
    _ = _ := by ring

theorem bandDerivativeTraceLinear_norm_le (R : ℝ) (hR : 0≤R) (x : ℝ≥0) (f : HalfLineL2) :
    ‖C.bandDerivativeTraceLinear R hR x f‖≤‖boundaryLift‖*(2+3*(R+(V.bound:ℝ)))*‖f‖ := by
  change ‖derivativeTraceAt x (C.bandToH2 R hR f)‖≤_
  calc
    _ ≤ ‖boundaryLift‖*(2*‖(C.bandToH2 R hR f:HalfLineL2)‖+
        3*‖h2SecondDerivative (C.bandToH2 R hR f)‖) := norm_derivativeTraceAt_le_graph _ _
    _ ≤ ‖boundaryLift‖*(2*‖f‖+3*((R+(V.bound:ℝ))*‖f‖)) :=
      mul_le_mul_of_nonneg_left
        (by linarith [C.bandToH2_norm_le R hR f,C.bandToH2_second_derivative_norm_le R hR f])
        (norm_nonneg boundaryLift)
    _ = _ := by ring

def bandTraceCLM (R : ℝ) (hR : 0≤R) (x : ℝ≥0) : HalfLineL2→L[ℂ]ℂ :=
  (C.bandTraceLinear R hR x).mkContinuous
    (‖boundaryLift‖*(3+2*(R+(V.bound:ℝ)))) (C.bandTraceLinear_norm_le R hR x)

def bandDerivativeTraceCLM (R : ℝ) (hR : 0≤R) (x : ℝ≥0) : HalfLineL2→L[ℂ]ℂ :=
  (C.bandDerivativeTraceLinear R hR x).mkContinuous
    (‖boundaryLift‖*(2+3*(R+(V.bound:ℝ)))) (C.bandDerivativeTraceLinear_norm_le R hR x)

def bandEvaluationVector (R : ℝ) (hR : 0≤R) (x : ℝ≥0) : HalfLineL2 :=
  (InnerProductSpace.toDual ℂ HalfLineL2).symm (C.bandTraceCLM R hR x)

def bandDerivativeVector (R : ℝ) (hR : 0≤R) (x : ℝ≥0) : HalfLineL2 :=
  (InnerProductSpace.toDual ℂ HalfLineL2).symm (C.bandDerivativeTraceCLM R hR x)

theorem bandEvaluationVector_inner (R : ℝ) (hR : 0≤R) (x : ℝ≥0) (f : HalfLineL2) :
    ⟪C.bandEvaluationVector R hR x,f⟫_ℂ=traceH2At x (C.bandToH2 R hR f) :=
  InnerProductSpace.toDual_symm_apply

theorem bandDerivativeVector_inner (R : ℝ) (hR : 0≤R) (x : ℝ≥0) (f : HalfLineL2) :
    ⟪C.bandDerivativeVector R hR x,f⟫_ℂ=derivativeTraceAt x (C.bandToH2 R hR f) :=
  InnerProductSpace.toDual_symm_apply

theorem norm_bandEvaluationVector_le (R : ℝ) (hR : 0≤R) (x : ℝ≥0) :
    ‖C.bandEvaluationVector R hR x‖≤‖boundaryLift‖*(3+2*(R+(V.bound:ℝ))) := by
  rw [bandEvaluationVector,LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (C.bandTraceLinear_norm_le R hR x)

theorem norm_bandDerivativeVector_le (R : ℝ) (hR : 0≤R) (x : ℝ≥0) :
    ‖C.bandDerivativeVector R hR x‖≤‖boundaryLift‖*(2+3*(R+(V.bound:ℝ))) := by
  rw [bandDerivativeVector,LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (C.bandDerivativeTraceLinear_norm_le R hR x)

theorem bandToH2_bandProjection (R : ℝ) (hR : 0≤R) (f : HalfLineL2) :
    C.bandToH2 R hR (C.bandProjection R f)=C.bandToH2 R hR f := by
  apply Subtype.ext
  have h := congrArg (fun T : HalfLineL2→L[ℂ]HalfLineL2 => T f) (C.bandProjection_idempotent R)
  exact h

theorem bandProjection_evaluationVector (R : ℝ) (hR : 0≤R) (x : ℝ≥0) :
    C.bandProjection R (C.bandEvaluationVector R hR x)=C.bandEvaluationVector R hR x := by
  apply ext_inner_right ℂ
  intro f
  have hs : ⟪C.bandProjection R (C.bandEvaluationVector R hR x),f⟫_ℂ=
      ⟪C.bandEvaluationVector R hR x,C.bandProjection R f⟫_ℂ :=
    (C.bandProjection_selfAdjoint R).isSymmetric _ _
  rw [hs,C.bandEvaluationVector_inner,C.bandEvaluationVector_inner,C.bandToH2_bandProjection]

theorem bandProjection_derivativeVector (R : ℝ) (hR : 0≤R) (x : ℝ≥0) :
    C.bandProjection R (C.bandDerivativeVector R hR x)=C.bandDerivativeVector R hR x := by
  apply ext_inner_right ℂ
  intro f
  have hs : ⟪C.bandProjection R (C.bandDerivativeVector R hR x),f⟫_ℂ=
      ⟪C.bandDerivativeVector R hR x,C.bandProjection R f⟫_ℂ :=
    (C.bandProjection_selfAdjoint R).isSymmetric _ _
  rw [hs,C.bandDerivativeVector_inner,C.bandDerivativeVector_inner,C.bandToH2_bandProjection]

end ACInstability.Continuum.CayleyRealization
