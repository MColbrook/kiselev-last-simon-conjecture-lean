module
public import ACInstability.Spectral.PoissonBoundary
public import ACInstability.Spectral.CauchyAnalytic

/-! Finite-vector form of the continuum Weyl representation. For a finite
spectral measure μ of the Weyl vector at i, Green's identity gives a real
constant plus z μ(ℝ)+(1+z²)∫(t-z)⁻¹dμ. Its imaginary part is the Poisson
transform of (1+t²)μ. The estimates below retain μ finite and therefore avoid
an unnecessary global finite-mass assumption on the boundary spectral measure. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology ENNReal
namespace ACInstability.Spectral

@[expose] def renormalizedCauchyTransform (μ : Measure ℝ) (a : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ)+z*(μ.real Set.univ : ℂ)+(1+z^2)*cauchyTransform μ z

@[expose] def renormalizedKernel (t : ℝ) (z : ℂ) : ℂ :=
  z+(1+z^2)*((t : ℂ)-z)⁻¹

theorem renormalizedKernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (z : ℂ) (hz : z.im ≠ 0) : Integrable (fun t => renormalizedKernel t z) μ :=
  (integrable_const z).add ((cauchy_kernel_integrable μ z hz).const_mul (1+z^2))

theorem renormalizedCauchyTransform_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    renormalizedCauchyTransform μ a z=(a : ℂ)+∫ t : ℝ, renormalizedKernel t z ∂μ := by
  simp only [renormalizedCauchyTransform, renormalizedKernel]
  rw [integral_add (integrable_const z) ((cauchy_kernel_integrable μ z hz).const_mul (1+z^2)),
    integral_const, integral_const_mul]
  simp only [Complex.real_smul, cauchyTransform]
  ring

theorem renormalizedKernel_im (t E y : ℝ) (hy : 0 < y) :
    (renormalizedKernel t ((E : ℂ)+(y : ℂ)*Complex.I)).im =
      (1+t^2)*lorentzKernel y (t-E) := by
  simp only [renormalizedKernel, Complex.add_im, Complex.add_re, Complex.mul_im,
    Complex.one_im, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one,
    zero_add, add_zero, pow_two, Complex.sub_re, Complex.sub_im,
    zero_sub, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  unfold lorentzKernel
  have hd : (t-E)*(t-E)+y*y ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg (t-E)])
  field_simp [hd]
  ring

theorem renormalized_im_eq_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a E : ℝ) {y : ℝ} (hy : 0 < y) :
    (renormalizedCauchyTransform μ a ((E : ℂ)+(y : ℂ)*Complex.I)).im =
      ∫ t : ℝ, (1+t^2)*lorentzKernel y (t-E) ∂μ := by
  have hz : ((E : ℂ)+(y : ℂ)*Complex.I).im ≠ 0 := by simpa using ne_of_gt hy
  rw [renormalizedCauchyTransform_integral μ a _ hz]
  simp only [Complex.add_im, Complex.ofReal_im, zero_add]
  have hi := integral_im (renormalizedKernel_integrable μ _ hz)
  simp only [RCLike.im_eq_complex_im] at hi
  rw [← hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => renormalizedKernel_im t E y hy)

theorem weighted_lorentz_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => (1+t^2)*lorentzKernel y (t-E)) μ := by
  have hz : ((E : ℂ)+(y : ℂ)*Complex.I).im ≠ 0 := by simpa using ne_of_gt hy
  have hi := (renormalizedKernel_integrable μ _ hz).im
  simp only [RCLike.im_eq_complex_im] at hi
  exact hi.congr (Filter.Eventually.of_forall fun t => renormalizedKernel_im t E y hy)

theorem weighted_lorentz_lower (t E : ℝ) {y : ℝ} (hy : 0 < y) :
    lorentzKernel y (t-E) ≤ (1+t^2)*lorentzKernel y (t-E) := by
  nlinarith [mul_nonneg (sq_nonneg t) (lorentzKernel_nonneg hy (t-E))]

theorem weighted_lorentz_upper (t E : ℝ) {y : ℝ} (hy : 0 < y) :
    (1+t^2)*lorentzKernel y (t-E) ≤
      2*y+(1+2*E^2)*lorentzKernel y (t-E) := by
  have hd : (t-E)^2+y^2 ≠ 0 := ne_of_gt (by positivity : 0 < (t-E)^2+y^2)
  calc
    _ ≤ (2*((t-E)^2+y^2)+(1+2*E^2))*lorentzKernel y (t-E) := by
      apply mul_le_mul_of_nonneg_right _ (lorentzKernel_nonneg hy _)
      nlinarith [sq_nonneg (t-2*E), sq_nonneg y]
    _ = _ := by unfold lorentzKernel; field_simp [hd]

theorem renormalized_im_lower (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a E : ℝ) {y : ℝ} (hy : 0 < y) :
    lorentzTransform μ E y ≤
      (renormalizedCauchyTransform μ a ((E : ℂ)+(y : ℂ)*Complex.I)).im := by
  rw [renormalized_im_eq_integral μ a E hy]
  exact integral_mono (lorentz_integrable μ E hy) (weighted_lorentz_integrable μ E hy)
    (fun t => weighted_lorentz_lower t E hy)

theorem renormalized_im_upper (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a E : ℝ) {y : ℝ} (hy : 0 < y) :
    (renormalizedCauchyTransform μ a ((E : ℂ)+(y : ℂ)*Complex.I)).im ≤
      2*y*μ.real Set.univ+(1+2*E^2)*lorentzTransform μ E y := by
  rw [renormalized_im_eq_integral μ a E hy]
  have hi := integral_mono (weighted_lorentz_integrable μ E hy)
    ((integrable_const (2*y)).add ((lorentz_integrable μ E hy).const_mul (1+2*E^2)))
    (fun t => weighted_lorentz_upper t E hy)
  change (∫ t : ℝ, (1+t^2)*lorentzKernel y (t-E) ∂μ) ≤
    (∫ t : ℝ, 2*y+(1+2*E^2)*lorentzKernel y (t-E) ∂μ) at hi
  rw [integral_add (integrable_const (2*y))
    ((lorentz_integrable μ E hy).const_mul (1+2*E^2)), integral_const,
    integral_const_mul] at hi
  simpa only [smul_eq_mul, lorentzTransform, mul_comm] using hi

theorem renormalized_im_pos (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : 0 < μ Set.univ) (a : ℝ) (z : ℂ) (hz : 0 < z.im) :
    0 < (renormalizedCauchyTransform μ a z).im := by
  have hlo := (lorentzTransform_pos μ hμ z.re hz).trans_le
    (renormalized_im_lower μ a z.re hz)
  simpa only [Complex.re_add_im] using hlo

theorem renormalized_nontangential_tendsto_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    (b E K : ℝ) (hK : 0 ≤ K)
    (hzero : Tendsto (lorentzTransform μ E) (𝓝[>] 0) (𝓝 0))
    (a y : ℕ → ℝ) (ha0 : Tendsto a atTop (𝓝 E))
    (hy0 : Tendsto y atTop (𝓝 0)) (hypos : ∀ n, 0 < y n)
    (ha : ∀ n, |a n-E| ≤ K*y n) :
    Tendsto (fun n => (renormalizedCauchyTransform μ b
      ((a n : ℂ)+(y n : ℂ)*Complex.I)).im) atTop (𝓝 0) := by
  have hpn := lorentz_nontangential_tendsto_zero μ E K hK hzero a y hy0 hypos ha
  have hupper : Tendsto (fun n => 2*y n*μ.real Set.univ+
      (1+2*(a n)^2)*lorentzTransform μ (a n) (y n)) atTop (𝓝 0) := by
    have ht := ((tendsto_const_nhds (x := (2 : ℝ))).mul hy0).mul_const (μ.real Set.univ)
    have hc := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (ha0.pow 2))
    simpa only [mul_zero, zero_mul, add_zero] using ht.add (hc.mul hpn)
  apply squeeze_zero (fun n =>
    (lorentzTransform_nonneg μ (a n) (hypos n)).trans (renormalized_im_lower μ b (a n) (hypos n)))
    (fun n => renormalized_im_upper μ b (a n) (hypos n)) hupper

theorem renormalized_nontangential_eventually_pos (μ : Measure ℝ) [IsFiniteMeasure μ]
    (b E K : ℝ) (hK : 0 ≤ K)
    (hpos : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), c ≤ lorentzTransform μ E r)
    (a y : ℕ → ℝ) (hy0 : Tendsto y atTop (𝓝 0)) (hypos : ∀ n, 0 < y n)
    (ha : ∀ n, |a n-E| ≤ K*y n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤
      (renormalizedCauchyTransform μ b ((a n : ℂ)+(y n : ℂ)*Complex.I)).im := by
  obtain ⟨c, hc, hevent⟩ := lorentz_nontangential_eventually_pos μ E K hK hpos a y hy0 hypos ha
  exact ⟨c, hc, hevent.mono fun n hn => hn.trans (renormalized_im_lower μ b (a n) (hypos n))⟩

end ACInstability.Spectral
