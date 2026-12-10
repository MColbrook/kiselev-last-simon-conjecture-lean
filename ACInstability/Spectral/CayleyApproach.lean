module
public import ACInstability.Spectral.Cayley

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Metric Complex
open scoped Topology ENNReal
namespace ACInstability.Spectral

@[expose] def radialDenominator (r θ : ℝ) : ℝ :=
  (1-r*Real.cos θ)^2+(r*Real.sin θ)^2

theorem radialDenominator_eq (r θ : ℝ) :
    radialDenominator r θ=1-2*r*Real.cos θ+r^2 := by
  dsimp [radialDenominator]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem radialDenominator_eq_normSq (r θ : ℝ) :
    radialDenominator r θ=Complex.normSq (1-circleMap 0 r θ) := by
  simp [radialDenominator, Complex.normSq_apply, circleMap_zero_re, circleMap_zero_im]
  ring

theorem radialDenominator_pos (r θ : ℝ) (hr : |r|<1) : 0<radialDenominator r θ := by
  rw [radialDenominator_eq_normSq]
  apply Complex.normSq_pos.mpr
  apply diskToUpper_den_ne
  simpa only [norm_circleMap_zero] using hr

theorem diskToUpper_radial_re (r θ : ℝ) :
    (diskToUpper (circleMap 0 r θ)).re = -2*r*Real.sin θ/radialDenominator r θ := by
  rw [diskToUpper_re, ← radialDenominator_eq_normSq, circleMap_zero_im]
  ring

theorem diskToUpper_radial_im (r θ : ℝ) :
    (diskToUpper (circleMap 0 r θ)).im = (1-r^2)/radialDenominator r θ := by
  rw [diskToUpper_im, ← radialDenominator_eq_normSq,
    Complex.normSq_eq_norm_sq, norm_circleMap_zero, sq_abs]

theorem radial_re_minus_boundary (r θ : ℝ) (hr : |r|<1)
    (hθ : θ∈Ioo 0 (2*Real.pi)) :
    (diskToUpper (circleMap 0 r θ)).re-boundaryEnergy θ =
      (-boundaryEnergy θ)*(1-r)^2/radialDenominator r θ := by
  rw [diskToUpper_radial_re, boundaryEnergy, radialDenominator_eq]
  have hd : 1-2*r*Real.cos θ+r^2 ≠ 0 := by
    rw [← radialDenominator_eq]
    exact ne_of_gt (radialDenominator_pos r θ hr)
  field_simp [hd, ne_of_gt (boundaryEnergy_den_pos hθ)]
  ring

/-- Every radial disk approach lies in an explicit fixed cone at its real
energy. This connects analytic boundary uniqueness to the Poisson estimates. -/
theorem diskToUpper_radial_nontangential (r θ : ℝ) (hr0 : 0≤r) (hr1 : r<1)
    (hθ : θ∈Ioo 0 (2*Real.pi)) :
    |(diskToUpper (circleMap 0 r θ)).re-boundaryEnergy θ| ≤
      |boundaryEnergy θ| * (diskToUpper (circleMap 0 r θ)).im := by
  have hr : |r|<1 := by rwa [abs_of_nonneg hr0]
  have hd := radialDenominator_pos r θ hr
  rw [radial_re_minus_boundary r θ hr hθ, abs_div, abs_mul, abs_neg,
    abs_of_nonneg (sq_nonneg (1-r)), abs_of_pos hd, diskToUpper_radial_im]
  have hs : (1-r)^2 ≤ 1-r^2 := by nlinarith
  calc
    |boundaryEnergy θ| * (1-r)^2/radialDenominator r θ ≤
        |boundaryEnergy θ| * (1-r^2)/radialDenominator r θ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) hd.le
    _ = _ := by ring

theorem radialDenominator_one_pos {θ : ℝ} (hθ : θ∈Ioo 0 (2*Real.pi)) :
    0<radialDenominator 1 θ := by
  rw [radialDenominator_eq]
  nlinarith [boundaryEnergy_den_pos hθ]

theorem radial_re_tendsto {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1))
    {θ : ℝ} (hθ : θ∈Ioo 0 (2*Real.pi)) :
    Tendsto (fun n => (diskToUpper (circleMap 0 (r n) θ)).re) atTop
      (𝓝 (boundaryEnergy θ)) := by
  have hc : Continuous (fun r : ℝ => radialDenominator r θ) := by
    unfold radialDenominator
    fun_prop
  have ht := (((tendsto_const_nhds (x:=(-2:ℝ))).mul hr).mul_const (Real.sin θ)).div
    (hc.continuousAt.tendsto.comp hr) (ne_of_gt (radialDenominator_one_pos hθ))
  have heq : -2*1*Real.sin θ/radialDenominator 1 θ=boundaryEnergy θ := by
    rw [show radialDenominator 1 θ=2*(1-Real.cos θ) by rw [radialDenominator_eq]; ring]
    dsimp [boundaryEnergy]
    field_simp [ne_of_gt (boundaryEnergy_den_pos hθ)]
  rw [heq] at ht
  have ht' : Tendsto (fun n => -2*r n*Real.sin θ/radialDenominator (r n) θ)
      atTop (𝓝 (boundaryEnergy θ)) := ht.congr' (Filter.Eventually.of_forall (fun n => rfl))
  simpa only [diskToUpper_radial_re] using ht'

theorem radial_im_tendsto {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1))
    {θ : ℝ} (hθ : θ∈Ioo 0 (2*Real.pi)) :
    Tendsto (fun n => (diskToUpper (circleMap 0 (r n) θ)).im) atTop (𝓝 0) := by
  have hc : Continuous (fun r : ℝ => radialDenominator r θ) := by
    unfold radialDenominator
    fun_prop
  have ht := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hr.pow 2)).div
    (hc.continuousAt.tendsto.comp hr) (ne_of_gt (radialDenominator_one_pos hθ))
  have ht' : Tendsto (fun n => (1-(r n)^2)/radialDenominator (r n) θ)
      atTop (𝓝 ((1-(1:ℝ)^2)/radialDenominator 1 θ)) :=
    ht.congr' (Filter.Eventually.of_forall (fun n => rfl))
  simpa only [diskToUpper_radial_im, one_pow, sub_self, zero_div] using ht'
end ACInstability.Spectral
