module
public import ACInstability.Spectral.Resolvent
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! Cauchy-transform and Poisson-kernel estimates for actual finite measures.
The resolvent norm estimate follows Adam Bornemann's Spectra/Kernel/Resolvent.lean
at 8dbaaf6728d1342ae16acf79fd7eef7c59b37e63 (Apache-2.0), generalized here
without the Spectra wrapper. Other elementary bounds are proved directly. -/

public noncomputable section
open MeasureTheory Metric
open scoped ENNReal
namespace ACInstability.Spectral

/-- The unnormalized Poisson kernel, the imaginary part of `(t-E-iy)⁻¹`. -/
@[expose] def lorentzKernel (y x : ℝ) : ℝ := y / (x^2+y^2)

theorem lorentzKernel_nonneg {y : ℝ} (hy : 0 < y) (x : ℝ) :
    0 ≤ lorentzKernel y x := by unfold lorentzKernel; positivity

theorem lorentzKernel_le_inv {y : ℝ} (hy : 0 < y) (x : ℝ) :
    lorentzKernel y x ≤ 1/y := by
  unfold lorentzKernel
  apply (div_le_div_iff₀ (by positivity : 0 < x^2+y^2) hy).mpr
  nlinarith [sq_nonneg x]

theorem lorentzKernel_continuous {y : ℝ} (hy : 0 < y) : Continuous (lorentzKernel y) := by
  unfold lorentzKernel
  exact continuous_const.div ((continuous_id.pow 2).add continuous_const)
    (fun x => ne_of_gt (by positivity : 0 < x^2+y^2))

theorem cauchy_kernel_norm_bound (z : ℂ) (hz : z.im ≠ 0) (t : ℝ) :
    ‖((t : ℂ)-z)⁻¹‖ ≤ 1/|z.im| := by
  have hb : |z.im| ≤ ‖(t : ℂ)-z‖ := by
    simpa using Complex.abs_im_le_norm ((t : ℂ)-z)
  rw [norm_inv, ← one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (abs_pos.mpr hz) hb

theorem cauchy_kernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (z : ℂ) (hz : z.im ≠ 0) : Integrable (fun t : ℝ => ((t : ℂ)-z)⁻¹) μ := by
  have hn (t : ℝ) : (t : ℂ)-z ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at hi
    exact hz hi
  apply (integrable_const (1/|z.im|)).mono'
    ((Complex.continuous_ofReal.sub continuous_const).inv₀ hn).aestronglyMeasurable
  exact Filter.Eventually.of_forall (cauchy_kernel_norm_bound z hz)

/-- The ordinary Poisson integral of a finite measure, without the factor `1/π`. -/
@[expose] def lorentzTransform (μ : Measure ℝ) (E y : ℝ) : ℝ :=
  ∫ t : ℝ, lorentzKernel y (t-E) ∂μ

theorem lorentz_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t => lorentzKernel y (t-E)) μ := by
  apply (integrable_const (1/y)).mono'
    ((lorentzKernel_continuous hy).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    change ‖lorentzKernel y (t-E)‖ ≤ 1/y
    rw [Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hy _)]
    exact lorentzKernel_le_inv hy _

theorem cauchy_kernel_im (t E y : ℝ) :
    (((t : ℂ)-((E : ℂ)+(y : ℂ)*Complex.I))⁻¹).im = lorentzKernel y (t-E) := by
  simp [Complex.inv_im, Complex.normSq_apply, lorentzKernel, pow_two]

theorem cauchyTransform_im_eq_lorentz (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E : ℝ) {y : ℝ} (hy : 0 < y) :
    (cauchyTransform μ ((E : ℂ)+(y : ℂ)*Complex.I)).im = lorentzTransform μ E y := by
  have hz : ((E : ℂ)+(y : ℂ)*Complex.I).im ≠ 0 := by simpa using ne_of_gt hy
  have h := integral_im (cauchy_kernel_integrable μ _ hz)
  simp only [RCLike.im_eq_complex_im] at h
  change (cauchyTransform μ ((E : ℂ)+(y : ℂ)*Complex.I)).im = _
  rw [cauchyTransform, ← h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => cauchy_kernel_im t E y

/-- Pointwise comparison of vertical and non-tangential Poisson kernels.
It is uniform in the evaluation coordinate `t`. -/
theorem lorentzKernel_nontangential_upper (K : ℝ) (hK : 0 ≤ K)
    (E a t : ℝ) {y : ℝ} (hy : 0 < y) (ha : |a-E| ≤ K*y) :
    lorentzKernel y (t-a) ≤ 2*(1+K^2)*lorentzKernel y (t-E) := by
  have hb : (a-E)^2 ≤ K^2*y^2 := by
    have hsq := sq_le_sq₀ (abs_nonneg (a-E)) (mul_nonneg hK hy.le) |>.mpr ha
    simpa [sq_abs, mul_pow] using hsq
  have hden : (t-E)^2+y^2 ≤ 2*(1+K^2)*((t-a)^2+y^2) := by
    nlinarith [sq_nonneg ((t-a)-(a-E)), sq_nonneg (t-a), sq_nonneg K]
  unfold lorentzKernel
  apply (div_le_iff₀ (by positivity : 0 < (t-a)^2+y^2)).mpr
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < (t-E)^2+y^2)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hden hy.le]

theorem lorentzTransform_nonneg (μ : Measure ℝ) (E : ℝ) {y : ℝ} (hy : 0 < y) :
    0 ≤ lorentzTransform μ E y :=
  integral_nonneg fun _ => lorentzKernel_nonneg hy _

/-- Positive local mass supplies a lower bound for the Poisson transform. -/
theorem lorentzTransform_ball_mass_lower (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E : ℝ) {y : ℝ} (hy : 0 < y) :
    μ.real (Metric.closedBall E y)/(2*y) ≤ lorentzTransform μ E y := by
  have hl (t : ℝ) (ht : t ∈ Metric.closedBall E y) :
      1/(2*y) ≤ lorentzKernel y (t-E) := by
    have hab : |t-E| ≤ y := by simpa [Real.dist_eq] using ht
    have hsq : (t-E)^2 ≤ y^2 := by
      have h := mul_self_le_mul_self (abs_nonneg (t-E)) hab
      simpa [pow_two, sq_abs] using h
    unfold lorentzKernel
    apply (div_le_div_iff₀ (by positivity : 0 < 2*y)
      (by positivity : 0 < (t-E)^2+y^2)).mpr
    nlinarith
  have hi := setIntegral_mono_on (integrable_const (1/(2*y)))
    (lorentz_integrable μ E hy).restrict isClosed_closedBall.measurableSet hl
  have hj := setIntegral_le_integral (s := Metric.closedBall E y)
    (lorentz_integrable μ E hy) (Filter.Eventually.of_forall fun _ => lorentzKernel_nonneg hy _)
  have hh := hi.trans hj
  simpa only [lorentzTransform, setIntegral_const, smul_eq_mul, mul_one_div] using hh

theorem lorentzTransform_nontangential_upper (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : ℝ) (hK : 0 ≤ K) (E a : ℝ) {y : ℝ} (hy : 0 < y) (ha : |a-E| ≤ K*y) :
    lorentzTransform μ a y ≤ 2*(1+K^2)*lorentzTransform μ E y := by
  have h := integral_mono (lorentz_integrable μ a hy)
    ((lorentz_integrable μ E hy).const_mul (2*(1+K^2)))
    (fun t => lorentzKernel_nontangential_upper K hK E a t hy ha)
  simpa only [lorentzTransform, integral_const_mul] using h

theorem lorentzTransform_nontangential_lower (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : ℝ) (hK : 0 ≤ K) (E a : ℝ) {y : ℝ} (hy : 0 < y) (ha : |a-E| ≤ K*y) :
    lorentzTransform μ E y ≤ 2*(1+K^2)*lorentzTransform μ a y := by
  apply lorentzTransform_nontangential_upper μ K hK a E hy
  simpa only [abs_sub_comm] using ha

end ACInstability.Spectral
