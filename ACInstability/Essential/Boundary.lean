module
public import ACInstability.Essential.Weyl
public import ACInstability.Spectral.ContinuumWeyl
public import ACInstability.Continuum.ResolventRegularity

/-! Actual separated-boundary resolvent differences have rank at most one.
Consequently the standard singular-sequence essential spectrum is independent
of Dirichlet versus every fixed real Robin boundary. No positivity claim is
made for an arbitrary Robin operator. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped InnerProductSpace LinearPMap BoundedContinuousFunction
namespace ACInstability.Continuum

namespace CayleyRealization
variable {boundary : LeftBoundary} {V : BoundedRealPotential}
  (C : CayleyRealization (schrodinger boundary V))

def resolventBoundaryTrace (z : ℂ) (hz : z.im ≠ 0) : HalfLineL2 →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM (𝕜 := ℂ) (0 : ℝ)).comp
    (C.resolventRepresentative z hz)

theorem resolventBoundaryTrace_apply (z : ℂ) (hz : z.im ≠ 0) (f : HalfLineL2) :
    C.resolventBoundaryTrace z hz f=traceH2 (C.resolventToH2 z hz f) :=
  continuousRepresentative_zero (h2ToH1 (C.resolventToH2 z hz f))

end CayleyRealization

theorem boundary_resolvent_sub_dirichlet (V : BoundedRealPotential)
    (boundary : LeftBoundary) (z : ℂ) (hz : z.im ≠ 0) :
    (cayleyRealization (schrodinger_isSelfAdjoint boundary V)).resolventOperator z hz-
      (weylCayley V).resolventOperator z hz=
      ((cayleyRealization (schrodinger_isSelfAdjoint boundary V)).resolventBoundaryTrace z hz).smulRight
        (weylSolution V z) := by
  let C := cayleyRealization (schrodinger_isSelfAdjoint boundary V)
  let D : CayleyRealization (schrodinger .dirichlet V) := weylCayley V
  apply ContinuousLinearMap.ext
  intro f
  let u := C.resolventToH2 z hz f
  let v := D.resolventToH2 z hz f
  have hu : maximalExpression V u-z • (u : HalfLineL2)=f := by
    have h := C.resolventOperator_rightInverse z hz f
    rw [schrodinger_eq_maximalExpression] at h
    exact h
  have hv : maximalExpression V v-z • (v : HalfLineL2)=f := by
    have h := D.resolventOperator_rightInverse z hz f
    rw [schrodinger_eq_maximalExpression] at h
    exact h
  have hd : maximalExpression V (u-v)=z • ((u-v : sobolevH2) : HalfLineL2) := by
    rw [map_sub]
    change maximalExpression V u-maximalExpression V v=z • ((u : HalfLineL2)-(v : HalfLineL2))
    linear_combination (norm := module) hu-hv
  have htrace : traceH2 v=0 :=
    (mem_dirichletSchrodinger_iff_trace V v).mp (D.resolventOperator_mem_domain z hz f)
  have he := homogeneous_eq_trace_smul_weyl V z hz (u-v) hd
  rw [map_sub,htrace,sub_zero] at he
  change C.resolventOperator z hz f-D.resolventOperator z hz f=
    C.resolventBoundaryTrace z hz f • weylSolution V z
  rw [C.resolventBoundaryTrace_apply]
  exact he

theorem boundary_resolvent_sub_dirichlet_compact (V : BoundedRealPotential)
    (boundary : LeftBoundary) (z : ℂ) (hz : z.im ≠ 0) :
    IsCompactOperator
      (((cayleyRealization (schrodinger_isSelfAdjoint boundary V)).resolventOperator z hz-
        (weylCayley V).resolventOperator z hz : HalfLineL2 →L[ℂ] HalfLineL2) :
          HalfLineL2 → HalfLineL2) := by
  rw [boundary_resolvent_sub_dirichlet]
  have hc : IsCompactOperator
      ((cayleyRealization (schrodinger_isSelfAdjoint boundary V)).resolventBoundaryTrace z hz) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  exact hc.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (weylSolution V z))

theorem schrodinger_essSpectrum_boundary (V : BoundedRealPotential)
    (boundary : LeftBoundary) :
    Essential.essSpectrum (schrodinger_isSelfAdjoint .dirichlet V)=
      Essential.essSpectrum (schrodinger_isSelfAdjoint boundary V) := by
  apply Essential.essSpectrum_eq_of_isCompactOperator_resolvent_sub
    (schrodinger_isSelfAdjoint .dirichlet V) (schrodinger_isSelfAdjoint boundary V)
  exact boundary_resolvent_sub_dirichlet_compact V boundary Complex.I (by simp)

end ACInstability.Continuum
