module
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
namespace ACInstability.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The complex Riesz map is a real continuous linear map. This records the
real differentiability needed for the spatial parameter, while retaining
the actual complex Hilbert-space representation. -/
@[expose] def rieszRealCLM : (H →L[ℂ] ℂ) →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := (InnerProductSpace.toDual ℂ H).symm
      map_add' f g := map_add _ _ _
      map_smul' r f := by
        apply ext_inner_right ℂ
        intro u
        rw [InnerProductSpace.toDual_symm_apply]
        change r • f u=inner ℂ ((r : ℂ) • (InnerProductSpace.toDual ℂ H).symm f) u
        rw [inner_smul_left,Complex.conj_ofReal,← Complex.real_smul,
          InnerProductSpace.toDual_symm_apply] }
    1 (fun f => by
      change ‖(InnerProductSpace.toDual ℂ H).symm f‖ ≤ 1*‖f‖
      simp only [LinearIsometryEquiv.norm_map,one_mul,le_refl])

@[simp] theorem rieszRealCLM_apply (f : H →L[ℂ] ℂ) :
    rieszRealCLM f=(InnerProductSpace.toDual ℂ H).symm f := rfl

theorem HasDerivAt.rieszReal {F : ℝ → H →L[ℂ] ℂ} {F' : H →L[ℂ] ℂ} {x : ℝ}
    (h : HasDerivAt F F' x) :
    HasDerivAt (fun s => rieszRealCLM (F s)) (rieszRealCLM F') x :=
  (rieszRealCLM (H := H)).hasFDerivAt.comp_hasDerivAt x h

end ACInstability.Spectral
