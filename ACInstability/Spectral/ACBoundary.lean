module
public import ACInstability.Spectral.RankOne
public import ACInstability.Spectral.PoissonBoundary
public import ACInstability.Spectral.CayleyApproach

/-! Equality modulo Lebesgue-null sets of the actual Jacobi and shifted
Jacobi AC density supports. The proof combines the proved Schur identity,
Poisson differentiation, and analytic boundary uniqueness; it does not assume
the existence of almost-everywhere finite Herglotz boundary values. -/

public noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction
namespace ACInstability.Spectral

theorem tendsto_atTop_of_sq_mul_lower (f g : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (hzero : Tendsto g atTop (𝓝 0))
    (hpos : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (f n)^2*g n) :
    Tendsto f atTop atTop := by
  obtain ⟨c, hc, hlow⟩ := hpos
  apply tendsto_atTop.mpr
  intro M
  have hD : 0 < M^2+1 := by positivity
  have hsmall : ∀ᶠ n in atTop, g n < c/(M^2+1) :=
    hzero.eventually (gt_mem_nhds (div_pos hc hD))
  filter_upwards [hlow, hsmall] with n hn hsmalln
  by_contra h
  have hlt : f n < M := lt_of_not_ge h
  have hM : 0 < M := lt_of_le_of_lt (hf n) hlt
  have hsq : (f n)^2 ≤ M^2+1 := by nlinarith [hf n]
  have hm := mul_le_mul_of_nonneg_right hsq (hg n)
  have hsmall' : (M^2+1)*g n < c := by
    simpa only [mul_comm] using (lt_div_iff₀ hD).mp hsmalln
  linarith

@[expose] def spectralRadius (n : ℕ) : ℝ := (n : ℝ)/(n+1)

theorem spectralRadius_nonneg (n : ℕ) : 0 ≤ spectralRadius n := by
  unfold spectralRadius
  positivity

theorem spectralRadius_lt_one (n : ℕ) : spectralRadius n < 1 := by
  unfold spectralRadius
  exact (div_lt_one (by positivity : 0 < (n : ℝ)+1)).mpr (by linarith)

theorem spectralRadius_abs_lt_one (n : ℕ) : |spectralRadius n| < 1 := by
  rw [abs_of_nonneg (spectralRadius_nonneg n)]
  exact spectralRadius_lt_one n

theorem spectralRadius_tendsto : Tendsto spectralRadius atTop (𝓝 1) :=
  tendsto_natCast_div_add_atTop (1 : ℝ)

/-- A fixed radial disk sequence gives a common non-tangential upper-half-plane
approach to every real energy. -/
@[expose] def spectralApproach (E : ℝ) (n : ℕ) : ℂ :=
  diskToUpper (circleMap 0 (spectralRadius n) (boundaryAngle E))

theorem spectralApproach_im_pos (E : ℝ) (n : ℕ) : 0 < (spectralApproach E n).im := by
  apply diskToUpper_pos
  simpa only [norm_circleMap_zero] using spectralRadius_abs_lt_one n

theorem spectralApproach_im_tendsto (E : ℝ) :
    Tendsto (fun n => (spectralApproach E n).im) atTop (𝓝 0) :=
  radial_im_tendsto spectralRadius_tendsto (boundaryAngle_mem E)

theorem spectralApproach_nontangential (E : ℝ) (n : ℕ) :
    |(spectralApproach E n).re-E| ≤ |E| * (spectralApproach E n).im := by
  simpa only [spectralApproach, boundaryEnergy_angle] using
    diskToUpper_radial_nontangential (spectralRadius n) (boundaryAngle E)
      (spectralRadius_nonneg n) (spectralRadius_lt_one n) (boundaryAngle_mem E)

theorem spectralApproach_tendsto (E : ℝ) :
    Tendsto (spectralApproach E) atTop (𝓝 (E : ℂ)) := by
  have hre : Tendsto (fun n => (spectralApproach E n).re) atTop (𝓝 E) := by
    simpa only [spectralApproach, boundaryEnergy_angle] using
      radial_re_tendsto spectralRadius_tendsto (boundaryAngle_mem E)
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (spectralApproach_im_tendsto E)).mul_const Complex.I)
  simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero,
    Complex.re_add_im] using hc

theorem cauchyTransform_im_eq_re_im (μ : Measure ℝ) [IsFiniteMeasure μ]
    (z : ℂ) (hz : 0 < z.im) :
    (cauchyTransform μ z).im = lorentzTransform μ z.re z.im := by
  simpa only [Complex.re_add_im] using cauchyTransform_im_eq_lorentz μ z.re hz

theorem ae_discreteACSupport_tail (v : ℕ →ᵇ ℝ) :
    ∀ᵐ E : ℝ ∂volume,
      (E ∈ discreteACSupport v ↔ E ∈ discreteACSupport (tailPotential v)) := by
  have hno := ae_not_tendsto_norm_atTop_of_upper_analytic
    (cauchyTransform (discreteMeasure v)) (discrete_cauchyTransform_analyticAt v)
    (discrete_cauchyTransform_im_pos v) spectralRadius spectralRadius_abs_lt_one
  have hnotail := ae_not_tendsto_norm_atTop_of_upper_analytic
    (cauchyTransform (discreteMeasure (tailPotential v)))
    (discrete_cauchyTransform_analyticAt (tailPotential v))
    (discrete_cauchyTransform_im_pos (tailPotential v)) spectralRadius spectralRadius_abs_lt_one
  filter_upwards [hno, hnotail,
    ae_lorentzTransform_zero_of_rnDeriv_zero (discreteMeasure v),
    ae_lorentzTransform_zero_of_rnDeriv_zero (discreteMeasure (tailPotential v)),
    ae_lorentzTransform_pos_of_rnDeriv_pos (discreteMeasure v),
    ae_lorentzTransform_pos_of_rnDeriv_pos (discreteMeasure (tailPotential v))]
    with E hnoE hnotailE hzD hzT hpD hpT
  let z := spectralApproach E
  let m := fun n => cauchyTransform (discreteMeasure v) (z n)
  let t := fun n => cauchyTransform (discreteMeasure (tailPotential v)) (z n)
  have hy : Tendsto (fun n => (z n).im) atTop (𝓝 0) := spectralApproach_im_tendsto E
  have hz : ∀ n, 0 < (z n).im := spectralApproach_im_pos E
  have hm : ∀ n, 0 < (m n).im := fun n => discrete_cauchyTransform_im_pos v _ (hz n)
  have ht : ∀ n, 0 < (t n).im := fun n =>
    discrete_cauchyTransform_im_pos (tailPotential v) _ (hz n)
  have hid (n : ℕ) := schur_im_identities (v 0) (z n) (m n) (t n)
    (discrete_cauchy_schur v (z n) (hz n))
  have himD (n : ℕ) : (m n).im=lorentzTransform (discreteMeasure v) (z n).re (z n).im :=
    cauchyTransform_im_eq_re_im _ _ (hz n)
  have himT (n : ℕ) : (t n).im=lorentzTransform (discreteMeasure (tailPotential v))
      (z n).re (z n).im := cauchyTransform_im_eq_re_im _ _ (hz n)
  change (0 < (discreteMeasure v).rnDeriv volume E ↔
    0 < (discreteMeasure (tailPotential v)).rnDeriv volume E)
  constructor
  · intro hd
    by_contra htail
    have htzero := hzT (nonpos_iff_eq_zero.mp (le_of_not_gt htail))
    have htz : Tendsto (fun n => (t n).im) atTop (𝓝 0) := by
      simpa only [← himT] using lorentz_nontangential_tendsto_zero
        (discreteMeasure (tailPotential v)) E |E| (abs_nonneg E) htzero
        (fun n => (z n).re) (fun n => (z n).im) hy hz (spectralApproach_nontangential E)
    have hmp : ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, c≤(m n).im := by
      simpa only [← himD] using lorentz_nontangential_eventually_pos
        (discreteMeasure v) E |E| (abs_nonneg E) (hpD hd)
        (fun n => (z n).re) (fun n => (z n).im) hy hz (spectralApproach_nontangential E)
    apply hnoE
    apply tendsto_atTop_of_sq_mul_lower (fun n => ‖m n‖)
      (fun n => (t n).im+(z n).im) (fun _ => norm_nonneg _)
      (fun n => by linarith [ht n, hz n])
      (by simpa only [zero_add] using htz.add hy)
    simpa only [← fun n => (hid n).1] using hmp
  · intro htpos
    by_contra hdir
    have hdzero := hzD (nonpos_iff_eq_zero.mp (le_of_not_gt hdir))
    have hdz : Tendsto (fun n => (m n).im) atTop (𝓝 0) := by
      simpa only [← himD] using lorentz_nontangential_tendsto_zero
        (discreteMeasure v) E |E| (abs_nonneg E) hdzero
        (fun n => (z n).re) (fun n => (z n).im) hy hz (spectralApproach_nontangential E)
    obtain ⟨c, hc, htp⟩ : ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, c≤(t n).im := by
      simpa only [← himT] using lorentz_nontangential_eventually_pos
        (discreteMeasure (tailPotential v)) E |E| (abs_nonneg E) (hpT htpos)
        (fun n => (z n).re) (fun n => (z n).im) hy hz (spectralApproach_nontangential E)
    have hddiv : Tendsto (fun n => ‖(v 0 : ℂ)-z n-t n‖) atTop atTop := by
      apply tendsto_atTop_of_sq_mul_lower _ (fun n => (m n).im)
        (fun _ => norm_nonneg _) (fun n => (hm n).le) hdz
      refine ⟨c, hc, ?_⟩
      filter_upwards [htp] with n hn
      rw [← (hid n).2]
      linarith [hz n]
    have hzb : ∀ᶠ n in atTop, ‖(v 0 : ℂ)-z n‖ ≤ ‖(v 0 : ℂ)-(E : ℂ)‖+1 := by
      have hlim := ((tendsto_const_nhds (x := (v 0 : ℂ))).sub
        (spectralApproach_tendsto E)).norm
      exact (hlim.eventually (gt_mem_nhds (by linarith))).mono (fun n hn => hn.le)
    apply hnotailE
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [hzb, hddiv.eventually_ge_atTop (‖(v 0 : ℂ)-(E : ℂ)‖+1+M)] with n hn hd
    change M ≤ ‖t n‖
    have htri := norm_sub_le ((v 0 : ℂ)-z n) (t n)
    linarith

end ACInstability.Spectral
