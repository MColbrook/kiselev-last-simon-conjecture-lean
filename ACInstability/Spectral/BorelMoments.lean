module
public import ACInstability.Continuum.SpectralMeasure

/-! Squared-vector moments for the genuine bounded Borel calculus. The first
identity extracts the proved norm-square calculation inside the attributed
Anderson/TauCeti `norm_borelCalculus_apply_le` proof (exact upstream revision
51e7e5f40bbbe47e6be3f05eb0baac3081b12969, Apache-2.0). -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped InnerProductSpace
namespace TauCeti.BorelCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H} (ha : IsStarNormal A) {f : spectrum ℂ A → ℂ}

theorem borelCalculus_norm_sq_moment (hf : IsBddMeasurable f) (ξ : H) :
    ‖borelCalculus ha hf ξ‖^2=∫ x, ‖f x‖^2 ∂diagMeasure ha ξ := by
  have hinner : inner ℂ (borelCalculus ha hf ξ) (borelCalculus ha hf ξ)=
      inner ℂ ξ ((borelCalculus ha hf.conj*borelCalculus ha hf) ξ) := by
    rw [borelCalculus_conj, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
  rw [← borelCalculus_mul, inner_borelCalculus_self] at hinner
  have hn : inner ℂ (borelCalculus ha hf ξ) (borelCalculus ha hf ξ)=
      ((‖borelCalculus ha hf ξ‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hn] at hinner
  have hre := congrArg Complex.re hinner
  rw [Complex.ofReal_re] at hre
  have hint : (∫ x, (starRingEnd ℂ) (f x)*f x ∂diagMeasure ha ξ).re=
      ∫ x, ((starRingEnd ℂ) (f x)*f x).re ∂diagMeasure ha ξ :=
    (integral_re ((hf.conj.mul hf).integrable _)).symm
  rw [hint] at hre
  rw [hre]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change ((starRingEnd ℂ) (f x)*f x).re = ‖f x‖^2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

end TauCeti.BorelCalculus

namespace ACInstability.Continuum.CayleyRealization
open TauCeti.BorelCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)

theorem realPVM_norm_sq_moment (f : ℝ → ℂ) (hf : Measurable f)
    (hb : IsBddMeasurable (fun w : spectrum ℂ C.unitaryOperator => f (C.realCoordinate w))) (ξ : H) :
    ∫ t : ℝ, ‖f t‖^2 ∂C.realPVM.diag ξ=‖borelCalculus C.isStarNormal hb ξ‖^2 := by
  rw [C.realPVM_diag,
    integral_map C.realCoordinate_measurable.aemeasurable (hf.norm.pow_const 2).aestronglyMeasurable]
  exact (borelCalculus_norm_sq_moment C.isStarNormal hb ξ).symm

end ACInstability.Continuum.CayleyRealization
