module
public import ACInstability.Continuum.BandEvaluation
public import ACInstability.Continuum.RepresentativeCell
public import ACInstability.Continuum.RepresentativeHolder
public import ACInstability.Continuum.OperatorDerivative
public import ACInstability.Spectral.ContinuumBoundaryVectors
public import ACInstability.Spectral.RieszReal

/-! The genuine spatial spectral-band Riesz vectors satisfy the actual
Hilbert-valued Schrödinger equation. Norm continuity is established from
the Sobolev Hölder estimate, before pointwise differentiation is upgraded
to operator-norm differentiation. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped InnerProductSpace LinearPMap Topology NNReal
namespace ACInstability.Continuum
open ACInstability.Spectral

theorem hasDerivAt_operator_of_apply_on_Ioo
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
    [SMulCommClass ℝ ℂ Y] [CompleteSpace Y]
    (E G : ℝ → X →L[ℂ] Y) (a b t : ℝ)
    (hG : ContinuousOn G (Ioo a b))
    (hE : ∀ s∈Ioo a b, ∀ u : X, HasDerivAt (fun r => E r u) (G s u) s)
    (ht : t∈Ioo a b) : HasDerivAt E (G t) t := by
  have hsub : Icc ((a+t)/2) ((t+b)/2) ⊆ Ioo a b := by
    intro s hs
    constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
  exact hasDerivAt_operator_of_apply E G ((a+t)/2) ((t+b)/2) t
    (hG.mono hsub) (fun s hs u => hE s (hsub hs) u)
    ⟨by linarith [ht.1],by linarith [ht.2]⟩

namespace CayleyRealization
variable {boundary : LeftBoundary} {V : BoundedRealPotential}
  (C : CayleyRealization (schrodinger boundary V))

theorem bandTraceCLM_norm_sub_le (R : ℝ) (hR : 0 ≤ R) (x y : ℝ≥0) :
    ‖C.bandTraceCLM R hR y-C.bandTraceCLM R hR x‖ ≤
      Real.sqrt (|(y:ℝ)-x|)*(2*(1+R+(V.bound:ℝ))) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖traceH2At y (C.bandToH2 R hR f)-traceH2At x (C.bandToH2 R hR f)‖ ≤ _
  rw [traceH2At_eq_continuousRepresentative,traceH2At_eq_continuousRepresentative]
  exact (continuousRepresentative_norm_sub_le (h2ToH1 (C.bandToH2 R hR f)) x y).trans
    (by
      have h := mul_le_mul_of_nonneg_left (C.bandToH2_first_derivative_norm_le R hR f)
        (Real.sqrt_nonneg (|(y:ℝ)-x|))
      change Real.sqrt (|(y:ℝ)-x|)*‖maximalDerivative (h2ToH1 (C.bandToH2 R hR f))‖ ≤ _ at h
      simpa only [mul_assoc] using h)

theorem bandDerivativeCLM_norm_sub_le (R : ℝ) (hR : 0 ≤ R) (x y : ℝ≥0) :
    ‖C.bandDerivativeTraceCLM R hR y-C.bandDerivativeTraceCLM R hR x‖ ≤
      Real.sqrt (|(y:ℝ)-x|)*(R+(V.bound:ℝ)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖derivativeTraceAt y (C.bandToH2 R hR f)-derivativeTraceAt x (C.bandToH2 R hR f)‖ ≤ _
  rw [derivativeTraceAt_eq_continuousRepresentative,derivativeTraceAt_eq_continuousRepresentative]
  exact (continuousRepresentative_norm_sub_le (h2FirstDerivative (C.bandToH2 R hR f)) x y).trans
    (by
      have h := mul_le_mul_of_nonneg_left (C.bandToH2_second_derivative_norm_le R hR f)
        (Real.sqrt_nonneg (|(y:ℝ)-x|))
      change Real.sqrt (|(y:ℝ)-x|)*‖maximalDerivative (h2FirstDerivative (C.bandToH2 R hR f))‖ ≤ _ at h
      simpa only [mul_assoc] using h)

theorem bandTraceCLM_continuous (R : ℝ) (hR : 0 ≤ R) :
    Continuous (C.bandTraceCLM R hR) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun y => norm_nonneg _) (fun y => C.bandTraceCLM_norm_sub_le R hR x y)
  have h : Continuous (fun y : ℝ≥0 =>
      Real.sqrt (|(y:ℝ)-x|)*(2*(1+R+(V.bound:ℝ)))) := by fun_prop
  have ht : Tendsto (fun y : ℝ≥0 => Real.sqrt (|(y:ℝ)-x|)*(2*(1+R+(V.bound:ℝ))))
      (nhds x) (nhds (Real.sqrt (|(x:ℝ)-x|)*(2*(1+R+(V.bound:ℝ))))) := h.continuousAt
  simpa only [sub_self,abs_zero,Real.sqrt_zero,zero_mul] using ht

theorem bandDerivativeCLM_continuous (R : ℝ) (hR : 0 ≤ R) :
    Continuous (C.bandDerivativeTraceCLM R hR) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun y => norm_nonneg _) (fun y => C.bandDerivativeCLM_norm_sub_le R hR x y)
  have h : Continuous (fun y : ℝ≥0 => Real.sqrt (|(y:ℝ)-x|)*(R+(V.bound:ℝ))) := by fun_prop
  have ht : Tendsto (fun y : ℝ≥0 => Real.sqrt (|(y:ℝ)-x|)*(R+(V.bound:ℝ)))
      (nhds x) (nhds (Real.sqrt (|(x:ℝ)-x|)*(R+(V.bound:ℝ)))) := h.continuousAt
  simpa only [sub_self,abs_zero,Real.sqrt_zero,zero_mul] using ht

@[expose] def bandTraceCLMReal (R : ℝ) (hR : 0 ≤ R) (x : ℝ) : HalfLineL2 →L[ℂ] ℂ :=
  C.bandTraceCLM R hR x.toNNReal

@[expose] def bandDerivativeCLMReal (R : ℝ) (hR : 0 ≤ R) (x : ℝ) : HalfLineL2 →L[ℂ] ℂ :=
  C.bandDerivativeTraceCLM R hR x.toNNReal

@[fun_prop] theorem bandTraceCLMReal_continuous (R : ℝ) (hR : 0 ≤ R) :
    Continuous (C.bandTraceCLMReal R hR) :=
  (C.bandTraceCLM_continuous R hR).comp continuous_real_toNNReal

@[fun_prop] theorem bandDerivativeCLMReal_continuous (R : ℝ) (hR : 0 ≤ R) :
    Continuous (C.bandDerivativeCLMReal R hR) :=
  (C.bandDerivativeCLM_continuous R hR).comp continuous_real_toNNReal

theorem bandTraceCLMReal_apply (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) (f : HalfLineL2) :
    C.bandTraceCLMReal R hR x f=continuousRepresentative (h2ToH1 (C.bandToH2 R hR f)) x := by
  change traceH2At x.toNNReal (C.bandToH2 R hR f)=_
  rw [traceH2At_eq_continuousRepresentative,Real.coe_toNNReal _ hx]

theorem bandDerivativeCLMReal_apply (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) (f : HalfLineL2) :
    C.bandDerivativeCLMReal R hR x f=continuousRepresentative (h2FirstDerivative (C.bandToH2 R hR f)) x := by
  change derivativeTraceAt x.toNNReal (C.bandToH2 R hR f)=_
  rw [derivativeTraceAt_eq_continuousRepresentative,Real.coe_toNNReal _ hx]

theorem bandToH2_expression (R : ℝ) (hR : 0 ≤ R) (f : HalfLineL2) :
    maximalExpression V (C.bandToH2 R hR f)=C.bandOperator R hR f := by
  have h := schrodinger_eq_maximalExpression boundary V (C.bandProjectionToDomain R hR f)
  change schrodinger boundary V ⟨C.bandProjection R f,C.bandProjection_mem_domain R hR f⟩=
    maximalExpression V (C.bandToH2 R hR f) at h
  rw [C.bandProjection_operator_action R hR f] at h
  exact h.symm

theorem bandTraceCLMReal_hasDerivAt (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (C.bandTraceCLMReal R hR) (C.bandDerivativeCLMReal R hR x) x := by
  apply hasDerivAt_operator_of_apply_on_Ioo _ _ 0 (x+1) x
    (C.bandDerivativeCLMReal_continuous R hR).continuousOn _ ⟨hx,by linarith⟩
  intro s hs f
  rw [C.bandDerivativeCLMReal_apply R hR s hs.1.le]
  apply (continuousRepresentative_h2_hasDerivAt (C.bandToH2 R hR f) s hs.1).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs.1] with r hr
  exact C.bandTraceCLMReal_apply R hR r hr.le f

theorem bandDerivativeCLMReal_hasDerivAt_on_cell
    (R : ℝ) (hR : 0 ≤ R) (a b : ℝ≥0) (v : ℝ)
    (hV : ∀ t∈Ioo (a:ℝ) b, V t=v) (x : ℝ) (hx : x∈Ioo (a:ℝ) b) :
    HasDerivAt (C.bandDerivativeCLMReal R hR)
      ((v : ℂ) • C.bandTraceCLMReal R hR x-
        (C.bandTraceCLMReal R hR x).comp (C.bandOperator R hR)) x := by
  let G : ℝ → HalfLineL2 →L[ℂ] ℂ := fun s =>
    (v : ℂ) • C.bandTraceCLMReal R hR s-
      (C.bandTraceCLMReal R hR s).comp (C.bandOperator R hR)
  have hGc : Continuous G := by
    dsimp only [G]
    fun_prop
  apply hasDerivAt_operator_of_apply_on_Ioo _ G a b x hGc.continuousOn _ hx
  intro s hs f
  let g : sobolevH1 := h2ToH1 (C.bandToH2 R hR (C.bandOperator R hR f))
  have hg : (g : HalfLineL2)=C.bandOperator R hR f := by
    have h := congrArg (fun T : HalfLineL2 →L[ℂ] HalfLineL2 => T f)
      (C.bandProjection_mul_bandOperator R hR)
    exact h
  have heq : maximalExpression V (C.bandToH2 R hR f)=(g : HalfLineL2) := by
    rw [hg,C.bandToH2_expression]
  have hd := (maximalExpression_cell_hasDerivAt V (C.bandToH2 R hR f) g a b v hV heq s hs).2
  have hs0 : 0 < s := a.property.trans_lt hs.1
  have hval : G s f=(v : ℂ)*continuousRepresentative (h2ToH1 (C.bandToH2 R hR f)) s-
      continuousRepresentative g s := by
    change (v : ℂ)*C.bandTraceCLMReal R hR s f-
      C.bandTraceCLMReal R hR s (C.bandOperator R hR f)=_
    rw [C.bandTraceCLMReal_apply R hR s hs0.le,
      C.bandTraceCLMReal_apply R hR s hs0.le]
  rw [hval]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs0] with r hr
  exact C.bandDerivativeCLMReal_apply R hR r hr.le f

@[expose] def bandEvaluationVectorReal (R : ℝ) (hR : 0 ≤ R) (x : ℝ) : HalfLineL2 :=
  C.bandEvaluationVector R hR x.toNNReal

@[expose] def bandDerivativeVectorReal (R : ℝ) (hR : 0 ≤ R) (x : ℝ) : HalfLineL2 :=
  C.bandDerivativeVector R hR x.toNNReal

theorem bandEvaluationVectorReal_continuous (R : ℝ) (hR : 0 ≤ R) :
    Continuous (C.bandEvaluationVectorReal R hR) :=
  (rieszRealCLM (H := HalfLineL2)).continuous.comp (C.bandTraceCLMReal_continuous R hR)

theorem bandDerivativeVectorReal_continuous (R : ℝ) (hR : 0 ≤ R) :
    Continuous (C.bandDerivativeVectorReal R hR) :=
  (rieszRealCLM (H := HalfLineL2)).continuous.comp (C.bandDerivativeCLMReal_continuous R hR)

theorem bandEvaluationVectorReal_hasDerivAt (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (C.bandEvaluationVectorReal R hR) (C.bandDerivativeVectorReal R hR x) x :=
  (C.bandTraceCLMReal_hasDerivAt R hR x hx).rieszReal

theorem bandDerivativeVectorReal_hasDerivAt_on_cell
    (R : ℝ) (hR : 0 ≤ R) (a b : ℝ≥0) (v : ℝ)
    (hV : ∀ t∈Ioo (a:ℝ) b, V t=v) (x : ℝ) (hx : x∈Ioo (a:ℝ) b) :
    HasDerivAt (C.bandDerivativeVectorReal R hR)
      (v • C.bandEvaluationVectorReal R hR x-
        C.bandOperator R hR (C.bandEvaluationVectorReal R hR x)) x := by
  have h := (C.bandDerivativeCLMReal_hasDerivAt_on_cell R hR a b v hV x hx).rieszReal
  have heq : rieszRealCLM ((v : ℂ) • C.bandTraceCLMReal R hR x-
      (C.bandTraceCLMReal R hR x).comp (C.bandOperator R hR))=
      v • C.bandEvaluationVectorReal R hR x-
        C.bandOperator R hR (C.bandEvaluationVectorReal R hR x) := by
    apply ext_inner_right ℂ
    intro f
    rw [rieszRealCLM_apply,InnerProductSpace.toDual_symm_apply,inner_sub_left]
    have hs := (C.bandOperator_selfAdjoint R hR).isSymmetric
      (C.bandEvaluationVectorReal R hR x) f
    change inner ℂ (C.bandOperator R hR (C.bandEvaluationVectorReal R hR x)) f=
      inner ℂ (C.bandEvaluationVectorReal R hR x) (C.bandOperator R hR f) at hs
    rw [hs]
    change (v : ℂ)*C.bandTraceCLMReal R hR x f-
      C.bandTraceCLMReal R hR x (C.bandOperator R hR f)=
      inner ℂ ((v : ℂ) • C.bandEvaluationVectorReal R hR x) f-
        inner ℂ (C.bandEvaluationVectorReal R hR x) (C.bandOperator R hR f)
    rw [inner_smul_left,Complex.conj_ofReal]
    rw [bandEvaluationVectorReal,C.bandEvaluationVector_inner,C.bandEvaluationVector_inner]
    rfl
  rw [heq] at h
  exact h

end CayleyRealization
end ACInstability.Continuum
