module

public import ACInstability.Floquet.WholeLineWeak
public import ACInstability.Floquet.BilinearAC
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Order.Compact

/-! Locally absolutely continuous representatives give the actual whole-line
weak derivative. The absolutely-continuous FTC is Mathlib's proof by Yizheng
Zhu, applied to real and imaginary projections; no pointwise differentiability
at the jumps of a periodic potential is assumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace ACInstability.Floquet.WholeLine

theorem projection_integral_eq_sub_of_ac (F G : ℝ → ℂ) (a b : ℝ)
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hD : ∀ᵐ x : ℝ, HasDerivAt F (G x) x)
    (hGi : IntervalIntegrable G volume a b) (A : ℂ →L[ℝ] ℝ) :
    A (∫ x in a..b, G x) = A (F b - F a) := by
  have hAC := A.lipschitz.comp_absolutelyContinuousOnInterval hF
  change AbsolutelyContinuousOnInterval (fun x : ℝ => A (F x)) a b at hAC
  rw [← A.intervalIntegral_comp_comm hGi, map_sub, ← hAC.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hD] with x hx hxab
  exact (A.hasFDerivAt.comp_hasDerivAt x hx).deriv.symm

theorem complex_integral_eq_sub_of_ac (F G : ℝ → ℂ) (a b : ℝ)
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hD : ∀ᵐ x : ℝ, HasDerivAt F (G x) x)
    (hGi : IntervalIntegrable G volume a b) :
    (∫ x in a..b, G x) = F b - F a := by
  apply Complex.ext
  · exact projection_integral_eq_sub_of_ac F G a b hF hD hGi Complex.reCLM
  · exact projection_integral_eq_sub_of_ac F G a b hF hD hGi Complex.imCLM

def innerBilinConverse : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap

theorem innerBilinConverse_apply (z w : ℂ) :
    innerBilinConverse z w = star z * w := rfl

theorem weak_pairing_of_locally_ac (F G : ℝ → ℂ)
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (hAC : ∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b)
    (hD : ∀ᵐ x : ℝ, HasDerivAt F (G x) x) (φ : WholeLineTest) :
    (∫ x : ℝ, star (F x) * testDerivative φ x) =
      -(∫ x : ℝ, star (G x) * φ x) := by
  let ψ := testDerivative φ
  have hFloc : LocallyIntegrableOn F univ volume :=
    (hF.locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have hGloc : LocallyIntegrableOn G univ volume :=
    (hG.locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have hFi : Integrable (fun x : ℝ => star (F x) * ψ x) := by
    simpa only [innerBilinConverse_apply, ContinuousLinearMap.flip_apply] using
      ψ.integrable_bilin innerBilinConverse.flip hFloc
  have hGi : Integrable (fun x : ℝ => star (G x) * φ x) := by
    simpa only [innerBilinConverse_apply, ContinuousLinearMap.flip_apply] using
      φ.integrable_bilin innerBilinConverse.flip hGloc
  let B : Set ℝ := tsupport (φ : ℝ → ℂ) ∪ tsupport (ψ : ℝ → ℂ)
  have hB : IsCompact B := φ.hasCompactSupport.union ψ.hasCompactSupport
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn
    (continuousOn_id : ContinuousOn (fun x : ℝ => x) B)
  let R := |C| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hBR (x : ℝ) (hx : x ∈ B) : -R < x ∧ x < R := by
    have hb := hC x hx
    rw [Real.norm_eq_abs] at hb
    change |x| ≤ C at hb
    have hh := abs_le.mp hb
    dsimp [R]
    constructor <;> linarith [hh.1, hh.2, le_abs_self C]
  have hφzero (x : ℝ) (hx : x ∉ B) : φ x = 0 := by
    by_contra hn
    exact hx (Or.inl (subset_tsupport _ hn))
  have hψzero (x : ℝ) (hx : x ∉ B) : ψ x = 0 := by
    by_contra hn
    exact hx (Or.inr (subset_tsupport _ hn))
  have hOutside (x : ℝ) (hx : x ∉ Ioc (-R) R) : x ∉ B := by
    intro hb
    exact hx ⟨(hBR x hb).1, (hBR x hb).2.le⟩
  let S : ℝ → ℂ := fun x => star (F x) * φ x
  let D : ℝ → ℂ := fun x => star (G x) * φ x + star (F x) * ψ x
  have hDi : Integrable D := hGi.add hFi
  have hSAC : AbsolutelyContinuousOnInterval S (-R) R := by
    have hφc : AbsolutelyContinuousOnInterval (φ : ℝ → ℂ) (-R) R :=
      (φ.contDiff.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
    simpa only [S, innerBilinConverse_apply] using
      bilinear_absolutelyContinuousOnInterval innerBilinConverse F (φ : ℝ → ℂ)
        (-R) R (hAC (-R) R) hφc
  have hSD : ∀ᵐ x : ℝ, HasDerivAt S (D x) x := by
    filter_upwards [hD] with x hx
    have hdφ : HasDerivAt (φ : ℝ → ℂ) (ψ x) x := by
      rw [testDerivative_apply]
      exact (φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hx
    exact hc.mul hdφ
  have hFtc := complex_integral_eq_sub_of_ac S D (-R) R hSAC hSD
    (show IntervalIntegrable D volume (-R) R from ⟨hDi.integrableOn, hDi.integrableOn⟩)
  have hneg : -R ∉ B := by intro hb; linarith [(hBR (-R) hb).1]
  have hpos : R ∉ B := by intro hb; linarith [(hBR R hb).2]
  have hEnds : S R - S (-R) = 0 := by simp [S, hφzero R hpos, hφzero (-R) hneg]
  rw [hEnds] at hFtc
  have hInd : (Ioc (-R) R).indicator D = D := by
    funext x
    by_cases hx : x ∈ Ioc (-R) R
    · simp [hx]
    · simp [hx, D, hφzero x (hOutside x hx), hψzero x (hOutside x hx)]
  have hGlob : (∫ x : ℝ, D x) = ∫ x in (-R)..R, D x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hh := integral_indicator (μ := volume) (s := Ioc (-R) R) measurableSet_Ioc (f := D)
    rw [hInd] at hh
    exact hh
  have hz : (∫ x : ℝ, D x) = 0 := hGlob.trans hFtc
  dsimp only [D] at hz
  rw [integral_add hGi hFi] at hz
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [add_comm] using hz

/-- A converse to the actual distributional definition, suitable for both
cutoff Bloch functions and their first derivatives. -/
theorem hasWeakDerivative_of_locally_ac (F G : ℝ → ℂ)
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (hAC : ∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b)
    (hD : ∀ᵐ x : ℝ, HasDerivAt F (G x) x) :
    HasWeakDerivative (hF.toLp F) (hG.toLp G) := by
  intro φ
  rw [L2.inner_def, L2.inner_def]
  have hLeft : (∫ x : ℝ, ⟪(hF.toLp F) x, (testToL2 (testDerivative φ)) x⟫_ℂ) =
      ∫ x : ℝ, star (F x) * testDerivative φ x := by
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, coeFn_testToL2 (testDerivative φ)] with x hx hφ
    simp only [hx, hφ, RCLike.inner_apply]
    exact mul_comm _ _
  have hRight : (∫ x : ℝ, ⟪(hG.toLp G) x, (testToL2 φ) x⟫_ℂ) =
      ∫ x : ℝ, star (G x) * φ x := by
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp, coeFn_testToL2 φ] with x hx hφ
    simp only [hx, hφ, RCLike.inner_apply]
    exact mul_comm _ _
  rw [hLeft, hRight]
  exact weak_pairing_of_locally_ac F G hF hG hAC hD φ
end ACInstability.Floquet.WholeLine
