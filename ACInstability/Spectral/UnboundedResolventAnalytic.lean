module
public import ACInstability.Continuum.SpectralResolvent
public import ACInstability.Spectral.CauchyAnalytic
public import Mathlib.Tactic.Module

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped InnerProductSpace LinearPMap Topology
attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus
namespace ACInstability.Continuum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Resolvent identity for actual two-sided partial-operator inverses. -/
theorem IsResolvent.sub_eq {A : H →ₗ.[ℂ] H} {z w : ℂ} {R S : H →L[ℂ] H}
    (hR : IsResolvent A z R) (hS : IsResolvent A w S) :
    R-S=(z-w) • (R*S) := by
  ext f
  have hleft := hR.leftInverse ⟨S f, hS.mem_domain f⟩
  have hright : A ⟨S f, hS.mem_domain f⟩=f+w • S f :=
    (sub_eq_iff_eq_add).mp (hS.rightInverse f)
  have heq : A ⟨S f, hS.mem_domain f⟩-z • S f=f-(z-w) • S f := by
    rw [hright]
    module
  rw [heq, map_sub, map_smul] at hleft
  change R f-S f=(z-w) • R (S f)
  rw [(sub_eq_iff_eq_add).mp hleft]
  abel

namespace CayleyRealization
variable {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)

@[expose] def operatorDenominator (z : ℂ) : H →L[ℂ] H :=
  Complex.I • (C.unitaryOperator+1)-z • (C.unitaryOperator-1)

def operatorDenominatorUnit (z : ℂ) (hz : z.im ≠ 0) : (H →L[ℂ] H)ˣ where
  val := C.operatorDenominator z
  inv := cfcHom C.isStarNormal (C.inverseDenominatorSymbol z hz)
  val_inv := C.cfc_denominator_mul_inverse z hz
  inv_val := by
    rw [operatorDenominator, ← C.cfc_denominatorSymbol, ← map_mul]
    have heq : C.inverseDenominatorSymbol z hz*C.denominatorSymbol z=1 := by
      ext w
      exact inv_mul_cancel₀ (C.denominatorSymbol_ne_zero z hz w)
    rw [heq, map_one]

/-- A parameter-only function, agreeing with the true resolvent off the real
axis; its all-complex definition is used solely to express analyticity. -/
@[expose] def totalResolvent (z : ℂ) : H →L[ℂ] H :=
  (C.unitaryOperator-1)*Ring.inverse (C.operatorDenominator z)

theorem totalResolvent_eq (z : ℂ) (hz : z.im ≠ 0) :
    C.totalResolvent z=C.resolventOperator z hz := by
  have h := Ring.inverse_unit (C.operatorDenominatorUnit z hz)
  change Ring.inverse (C.operatorDenominator z)=
    cfcHom C.isStarNormal (C.inverseDenominatorSymbol z hz) at h
  exact congrArg (fun T => (C.unitaryOperator-1)*T) h

theorem totalResolvent_analyticAt (z : ℂ) (hz : z.im ≠ 0) :
    AnalyticAt ℂ C.totalResolvent z := by
  have hi := analyticAt_inverse (𝕜 := ℂ) (C.operatorDenominatorUnit z hz)
  change AnalyticAt ℂ Ring.inverse (C.operatorDenominator z) at hi
  have hd : AnalyticAt ℂ C.operatorDenominator z :=
    analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  have hc := hi.comp (f := C.operatorDenominator) hd
  exact analyticAt_const.mul hc

theorem vectorCauchyTransform_analyticAt (ξ : H) (z : ℂ) (hz : z.im ≠ 0) :
    AnalyticAt ℂ (ACInstability.Spectral.cauchyTransform (C.realPVM.diag ξ)) z := by
  have he := ((ContinuousLinearMap.apply ℂ H ξ).analyticAt _).comp
    (C.totalResolvent_analyticAt z hz)
  have hi := ((innerSL ℂ ξ).analyticAt _).comp he
  apply hi.congr
  have hne : ∀ᶠ w : ℂ in 𝓝 z, w.im ≠ 0 :=
    (isOpen_ne.preimage Complex.continuous_im).mem_nhds hz
  filter_upwards [hne] with w hw
  change inner ℂ ξ (C.totalResolvent w ξ)=_
  rw [C.totalResolvent_eq w hw]
  exact (C.integral_realPVM_resolvent w hw ξ).symm

end CayleyRealization
end ACInstability.Continuum
