module
public import ACInstability.Spectral.CauchyKernel
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! Dyadic Poisson estimates and measure differentiation. These estimates apply
to genuine finite Borel measures; no spectral assumption replaces their proof. -/

public noncomputable section
open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
namespace ACInstability.Spectral

@[expose] def dyadicPoissonBump (E y : ℝ) (k : ℕ) : ℝ → ℝ≥0∞ :=
  (closedBall E ((2 : ℝ)^k*y)).indicator
    (fun _ => ENNReal.ofReal (4 / (((2 : ℝ)^k)^2*y)))

theorem lorentzKernel_le_dyadic_sum (E t : ℝ) {y : ℝ} (hy : 0 < y) :
    ENNReal.ofReal (lorentzKernel y (t-E)) ≤ ∑' k : ℕ, dyadicPoissonBump E y k t := by
  have hg : Tendsto (fun k : ℕ => (2 : ℝ)^k*y) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hy
  have hex : ∃ k : ℕ, dist t E ≤ (2 : ℝ)^k*y :=
    (hg.eventually_ge_atTop (dist t E)).exists
  let k := Nat.find hex
  have hk : dist t E ≤ (2 : ℝ)^k*y := Nat.find_spec hex
  have hmin : ∀ j < k, ¬ dist t E ≤ (2 : ℝ)^j*y := fun j hj => Nat.find_min hex hj
  have hbound : lorentzKernel y (t-E) ≤ 4 / (((2 : ℝ)^k)^2*y) := by
    by_cases hz : k = 0
    · rw [hz]
      simp only [pow_zero, one_pow, one_mul]
      exact (lorentzKernel_le_inv hy _).trans
        (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4) hy.le)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
      have hsmall : (2 : ℝ)^j*y < dist t E := lt_of_not_ge (hmin j (by omega))
      have hsq : ((2 : ℝ)^j*y)^2 ≤ (t-E)^2 := by
        have hh : (2 : ℝ)^j*y ≤ |t-E| := by simpa [Real.dist_eq] using hsmall.le
        have hpp : 0 ≤ (2 : ℝ)^j*y := by positivity
        have hh2 := mul_self_le_mul_self hpp hh
        simpa [pow_two, sq_abs] using hh2
      rw [hj, pow_succ (2 : ℝ) j]
      have hp : (2 : ℝ)^j ≠ 0 := by positivity
      have hcoef : 4 / (((2 : ℝ)^j*2)^2*y) = 1 / (((2 : ℝ)^j)^2*y) := by
        field_simp
        ring
      rw [hcoef]
      unfold lorentzKernel
      apply (div_le_div_iff₀ (by positivity : 0 < (t-E)^2+y^2)
        (by positivity : 0 < ((2 : ℝ)^j)^2*y)).mpr
      nlinarith [sq_nonneg y]
  calc
    ENNReal.ofReal (lorentzKernel y (t-E)) ≤
      ENNReal.ofReal (4 / (((2 : ℝ)^k)^2*y)) := ENNReal.ofReal_le_ofReal hbound
    _ = dyadicPoissonBump E y k t := by
      simp only [dyadicPoissonBump, Set.indicator_of_mem (mem_closedBall.mpr hk)]
    _ ≤ _ := ENNReal.le_tsum (f := fun k : ℕ => dyadicPoissonBump E y k t) k

/-- A global bound on centered interval masses controls the entire Poisson
integral, with an explicit universal constant. -/
theorem lorentz_lintegral_le_of_ball_bound (μ : Measure ℝ) (E D : ℝ) (hD : 0 ≤ D)
    (hmass : ∀ r : ℝ, 0 < r → μ (closedBall E r) ≤ ENNReal.ofReal (D*r))
    {y : ℝ} (hy : 0 < y) :
    ∫⁻ t : ℝ, ENNReal.ofReal (lorentzKernel y (t-E)) ∂μ ≤ ENNReal.ofReal (8*D) := by
  have hmeas (k : ℕ) : Measurable (dyadicPoissonBump E y k) :=
    measurable_const.indicator isClosed_closedBall.measurableSet
  have hsingle (k : ℕ) : ∫⁻ t : ℝ, dyadicPoissonBump E y k t ∂μ ≤
      ENNReal.ofReal (4*D*(1/2 : ℝ)^k) := by
    rw [dyadicPoissonBump, lintegral_indicator_const isClosed_closedBall.measurableSet]
    have hmul : ENNReal.ofReal (4 / (((2 : ℝ)^k)^2*y)) * μ (closedBall E ((2 : ℝ)^k*y)) ≤
        ENNReal.ofReal (4 / (((2 : ℝ)^k)^2*y)) * ENNReal.ofReal (D*((2 : ℝ)^k*y)) :=
      mul_le_mul le_rfl (hmass ((2 : ℝ)^k*y) (by positivity)) (by positivity) (by positivity)
    have hc : 0 ≤ 4 / (((2 : ℝ)^k)^2*y) := by positivity
    rw [← ENNReal.ofReal_mul hc] at hmul
    have halg : (4 / (((2 : ℝ)^k)^2*y))*(D*((2 : ℝ)^k*y)) =
        4*D*(1/2 : ℝ)^k := by
      rw [one_div_pow]
      have hp : (2 : ℝ)^k ≠ 0 := by positivity
      field_simp <;> ring
    simpa only [halg] using hmul
  calc
    ∫⁻ t : ℝ, ENNReal.ofReal (lorentzKernel y (t-E)) ∂μ ≤
        ∫⁻ t : ℝ, ∑' k : ℕ, dyadicPoissonBump E y k t ∂μ :=
      lintegral_mono fun t => lorentzKernel_le_dyadic_sum E t hy
    _ = ∑' k : ℕ, ∫⁻ t : ℝ, dyadicPoissonBump E y k t ∂μ :=
      lintegral_tsum (fun k => (hmeas k).aemeasurable)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (4*D*(1/2 : ℝ)^k) := ENNReal.tsum_le_tsum hsingle
    _ = ENNReal.ofReal (∑' k : ℕ, 4*D*(1/2 : ℝ)^k) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        (summable_geometric_two.mul_left (4*D))).symm
    _ = ENNReal.ofReal (8*D) := by rw [tsum_mul_left, tsum_geometric_two]; congr 1; ring

theorem lorentzTransform_le_of_ball_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E D : ℝ) (hD : 0 ≤ D)
    (hmass : ∀ r : ℝ, 0 < r → μ (closedBall E r) ≤ ENNReal.ofReal (D*r))
    {y : ℝ} (hy : 0 < y) : lorentzTransform μ E y ≤ 8*D := by
  have h := lorentz_lintegral_le_of_ball_bound μ E D hD hmass hy
  rw [← ofReal_integral_eq_lintegral_ofReal (lorentz_integrable μ E hy)
    (Filter.Eventually.of_forall fun _ => lorentzKernel_nonneg hy _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 8*D)).mp h

theorem restrict_ball_global_bound (μ : Measure ℝ) (E D R : ℝ) (hD : 0 ≤ D) (hR : 0 < R)
    (hmass : ∀ r : ℝ, 0 < r → r ≤ R → μ (closedBall E r) ≤ ENNReal.ofReal (D*r)) :
    ∀ r : ℝ, 0 < r → (μ.restrict (closedBall E R)) (closedBall E r) ≤ ENNReal.ofReal (D*r) := by
  intro r hr
  rw [Measure.restrict_apply isClosed_closedBall.measurableSet]
  by_cases hrR : r ≤ R
  · exact (measure_mono inter_subset_left).trans (hmass r hr hrR)
  · exact (measure_mono inter_subset_right).trans
      ((hmass R hR le_rfl).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hrR)) hD)))

theorem lorentzTransform_far_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E R : ℝ) (hR : 0 < R) {y : ℝ} (hy : 0 < y) :
    lorentzTransform (μ.restrict (closedBall E R)ᶜ) E y ≤ (μ.real univ/R^2)*y := by
  have hp (t : ℝ) (ht : t ∈ (closedBall E R)ᶜ) :
      ‖lorentzKernel y (t-E)‖ ≤ y/R^2 := by
    have hab : R < |t-E| := by
      simpa only [mem_compl_iff, mem_closedBall, Real.dist_eq, not_le] using ht
    have hsq : R^2 ≤ (t-E)^2 := by
      have h := mul_self_le_mul_self hR.le hab.le
      simpa [pow_two, sq_abs] using h
    rw [Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hy _)]
    unfold lorentzKernel
    apply div_le_div_of_nonneg_left hy.le (sq_pos_of_pos hR)
    nlinarith [sq_nonneg y]
  have hnorm := norm_setIntegral_le_of_norm_le_const
    (μ := μ) (s := (closedBall E R)ᶜ) (measure_lt_top _ _) hp
  have hmass : μ.real (closedBall E R)ᶜ ≤ μ.real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))
  calc
    lorentzTransform (μ.restrict (closedBall E R)ᶜ) E y ≤
        ‖∫ t in (closedBall E R)ᶜ, lorentzKernel y (t-E) ∂μ‖ := Real.le_norm_self _
    _ ≤ (y/R^2)*μ.real (closedBall E R)ᶜ := hnorm
    _ ≤ (y/R^2)*μ.real univ := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

/-- Zero upper density at an energy forces the Poisson integral to vanish
there. The proof uses a local restriction, the checked dyadic bound, and a
vanishing far-field estimate. -/
theorem lorentzTransform_tendsto_zero_of_ball_ratio (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E : ℝ) (hlim : Tendsto (fun r : ℝ => μ.real (closedBall E r)/r) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (lorentzTransform μ E) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hD : 0 < ε/16 := by positivity
  have hevent : {r : ℝ | μ.real (closedBall E r)/r < ε/16} ∈ 𝓝[>] (0 : ℝ) :=
    hlim.eventually (gt_mem_nhds hD)
  obtain ⟨R, hR, hRgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hevent
  have hlocal (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      μ (closedBall E r) ≤ ENNReal.ofReal ((ε/16)*r) := by
    have hh : μ.real (closedBall E r)/r < ε/16 := hRgood ⟨hr, hrR⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (closedBall E r))]
    exact ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hr).mp hh).le
  have hnear (y : ℝ) (hy : 0 < y) :
      lorentzTransform (μ.restrict (closedBall E R)) E y ≤ ε/2 := by
    have h := lorentzTransform_le_of_ball_bound (μ.restrict (closedBall E R)) E (ε/16)
      hD.le (restrict_ball_global_bound μ E (ε/16) R hD.le hR hlocal) hy
    linarith
  have htail0 : Tendsto (fun y : ℝ => (μ.real univ/R^2)*y) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := μ.real univ/R^2)).mul hid
  have htail : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), (μ.real univ/R^2)*y < ε/2 :=
    htail0.eventually (gt_mem_nhds (by positivity : 0 < ε/2))
  filter_upwards [self_mem_nhdsWithin, htail] with y hy hytail
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lorentzTransform_nonneg μ E hy)]
  have hadd : lorentzTransform μ E y =
      lorentzTransform (μ.restrict (closedBall E R)) E y +
      lorentzTransform (μ.restrict (closedBall E R)ᶜ) E y := by
    exact (integral_add_compl isClosed_closedBall.measurableSet (lorentz_integrable μ E hy)).symm
  rw [hadd]
  linarith [hnear y hy, lorentzTransform_far_le μ E R hR hy]

theorem lorentzTransform_eventually_pos_of_ball_ratio (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E d : ℝ) (hd : 0 < d)
    (hlim : Tendsto (fun r : ℝ => μ.real (closedBall E r)/r) (𝓝[>] 0) (𝓝 d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), c ≤ lorentzTransform μ E y := by
  refine ⟨d/4, by positivity, ?_⟩
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), d/2 < μ.real (closedBall E r)/r :=
    hlim.eventually (lt_mem_nhds (by linarith : d/2 < d))
  filter_upwards [self_mem_nhdsWithin, hevent] with y hy hh
  have hlow := lorentzTransform_ball_mass_lower μ E hy
  have heq : μ.real (closedBall E y)/(2*y) = (μ.real (closedBall E y)/y)/2 := by ring
  rw [heq] at hlow
  linarith

/-- Besicovitch differentiation specialized to the ordinary real interval
mass ratio, including the factor two from the interval length. -/
theorem ae_ball_ratio_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ E : ℝ ∂volume,
      Tendsto (fun r : ℝ => μ.real (closedBall E r)/r) (𝓝[>] 0)
        (𝓝 (2*(μ.rnDeriv volume E).toReal)) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ (volume : Measure ℝ),
    Measure.rnDeriv_lt_top μ (volume : Measure ℝ)] with E hratio htop
  have hreal := (ENNReal.tendsto_toReal htop.ne).comp hratio
  have htwo := (tendsto_const_nhds (x := (2 : ℝ))).mul hreal
  apply htwo.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrpos : 0 < r := hr
  simp only [Function.comp_def]
  rw [ENNReal.toReal_div, Real.volume_closedBall,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r)]
  change 2*(μ.real (closedBall E r)/(2*r)) = μ.real (closedBall E r)/r
  ring

/-- The zero-density implication needed for boundary-condition AC invariance.
It concerns the true Radon–Nikodym derivative, not a transfer predicate. -/
theorem ae_lorentzTransform_zero_of_rnDeriv_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ E : ℝ ∂volume, μ.rnDeriv volume E = 0 →
      Tendsto (lorentzTransform μ E) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_ball_ratio_tendsto μ] with E hratio hzero
  apply lorentzTransform_tendsto_zero_of_ball_ratio μ E
  simpa only [hzero, ENNReal.toReal_zero, mul_zero] using hratio

/-- Positive RN density supplies an eventual positive Poisson lower bound. -/
theorem ae_lorentzTransform_pos_of_rnDeriv_pos (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ E : ℝ ∂volume, 0 < μ.rnDeriv volume E →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), c ≤ lorentzTransform μ E y := by
  filter_upwards [ae_ball_ratio_tendsto μ, Measure.rnDeriv_lt_top μ (volume : Measure ℝ)]
    with E hratio htop hpos
  apply lorentzTransform_eventually_pos_of_ball_ratio μ E (2*(μ.rnDeriv volume E).toReal)
  · exact mul_pos (by norm_num) (ENNReal.toReal_pos (ne_of_gt hpos) htop.ne)
  · exact hratio

theorem lorentz_nontangential_tendsto_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E K : ℝ) (hK : 0 ≤ K)
    (hzero : Tendsto (lorentzTransform μ E) (𝓝[>] 0) (𝓝 0))
    (a y : ℕ → ℝ) (hy0 : Tendsto y atTop (𝓝 0)) (hypos : ∀ n, 0 < y n)
    (ha : ∀ n, |a n-E| ≤ K*y n) :
    Tendsto (fun n => lorentzTransform μ (a n) (y n)) atTop (𝓝 0) := by
  have hy : Tendsto y atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy0, Filter.Eventually.of_forall hypos⟩
  apply squeeze_zero (fun n => lorentzTransform_nonneg μ (a n) (hypos n))
    (fun n => lorentzTransform_nontangential_upper μ K hK E (a n) (hypos n) (ha n))
  simpa using (tendsto_const_nhds (x := 2*(1+K^2))).mul (hzero.comp hy)

theorem lorentz_nontangential_eventually_pos (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E K : ℝ) (hK : 0 ≤ K)
    (hpos : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), c ≤ lorentzTransform μ E r)
    (a y : ℕ → ℝ) (hy0 : Tendsto y atTop (𝓝 0)) (hypos : ∀ n, 0 < y n)
    (ha : ∀ n, |a n-E| ≤ K*y n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ lorentzTransform μ (a n) (y n) := by
  obtain ⟨c, hc, hevent⟩ := hpos
  have hC : 0 < 2*(1+K^2) := by positivity
  refine ⟨c/(2*(1+K^2)), div_pos hc hC, ?_⟩
  have hy : Tendsto y atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy0, Filter.Eventually.of_forall hypos⟩
  filter_upwards [hy.eventually hevent] with n hn
  apply (div_le_iff₀ hC).mpr
  calc
    c ≤ lorentzTransform μ E (y n) := hn
    _ ≤ 2*(1+K^2)*lorentzTransform μ (a n) (y n) :=
      lorentzTransform_nontangential_lower μ K hK E (a n) (hypos n) (ha n)
    _ = _ := mul_comm _ _

end ACInstability.Spectral
