module
public import ACInstability.Spectral.RenormalizedCauchy
public import ACInstability.Spectral.ACBoundary

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Topology ENNReal
namespace ACInstability.Spectral

theorem spectralApproach_re_tendsto (E : ℝ) :
    Tendsto (fun n => (spectralApproach E n).re) atTop (𝓝 E) := by
  simpa only [Complex.ofReal_re, Function.comp_def] using
    Complex.continuous_re.continuousAt.tendsto.comp (spectralApproach_tendsto E)

theorem ae_im_approach_zero_of_renormalized (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a : ℝ) (m : ℂ → ℂ)
    (hrep : ∀ z : ℂ, 0 < z.im → m z=renormalizedCauchyTransform μ a z) :
    ∀ᵐ E : ℝ ∂volume, μ.rnDeriv volume E=0 →
      Tendsto (fun n => (m (spectralApproach E n)).im) atTop (𝓝 0) := by
  filter_upwards [ae_lorentzTransform_zero_of_rnDeriv_zero μ] with E hzero hRN
  have h := renormalized_nontangential_tendsto_zero μ a E |E| (abs_nonneg E) (hzero hRN)
    (fun n => (spectralApproach E n).re) (fun n => (spectralApproach E n).im)
    (spectralApproach_re_tendsto E) (spectralApproach_im_tendsto E)
    (spectralApproach_im_pos E) (spectralApproach_nontangential E)
  apply h.congr'
  exact Filter.Eventually.of_forall fun n => by
    change (renormalizedCauchyTransform μ a
      (((spectralApproach E n).re : ℂ)+((spectralApproach E n).im : ℂ)*Complex.I)).im=
      (m (spectralApproach E n)).im
    rw [Complex.re_add_im, hrep _ (spectralApproach_im_pos E n)]

theorem ae_im_approach_pos_of_renormalized (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a : ℝ) (m : ℂ → ℂ)
    (hrep : ∀ z : ℂ, 0 < z.im → m z=renormalizedCauchyTransform μ a z) :
    ∀ᵐ E : ℝ ∂volume, 0 < μ.rnDeriv volume E →
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, c≤(m (spectralApproach E n)).im := by
  filter_upwards [ae_lorentzTransform_pos_of_rnDeriv_pos μ] with E hpos hRN
  obtain ⟨c,hc,he⟩ := renormalized_nontangential_eventually_pos μ a E |E| (abs_nonneg E) (hpos hRN)
    (fun n => (spectralApproach E n).re) (fun n => (spectralApproach E n).im)
    (spectralApproach_im_tendsto E) (spectralApproach_im_pos E) (spectralApproach_nontangential E)
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with n hn
  simpa only [Complex.re_add_im, hrep _ (spectralApproach_im_pos E n)] using hn

/-- Finite-vector boundary measures of reciprocal Herglotz functions have the
same AC-density support. Every analytic/measure hypothesis is explicit here;
the actual Dirichlet/Robin realization supplies them in the application. -/
theorem ae_rnDeriv_pos_iff_of_reciprocal_representation
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a d b : ℝ) (m t : ℂ → ℂ)
    (hm : ∀ z, 0 < z.im → AnalyticAt ℂ m z)
    (ht : ∀ z, 0 < z.im → AnalyticAt ℂ t z)
    (hmp : ∀ z, 0 < z.im → 0 < (m z).im)
    (htp : ∀ z, 0 < z.im → 0 < (t z).im)
    (hmrep : ∀ z, 0 < z.im → m z=renormalizedCauchyTransform μ a z)
    (htrep : ∀ z, 0 < z.im → t z=renormalizedCauchyTransform ν d z)
    (hrec : ∀ z, 0 < z.im → t z=((b : ℂ)-m z)⁻¹) :
    ∀ᵐ E : ℝ ∂volume, 0 < μ.rnDeriv volume E ↔ 0 < ν.rnDeriv volume E := by
  have hnoM := ae_not_tendsto_norm_atTop_of_upper_analytic m hm hmp
    spectralRadius spectralRadius_abs_lt_one
  have hnoT := ae_not_tendsto_norm_atTop_of_upper_analytic t ht htp
    spectralRadius spectralRadius_abs_lt_one
  filter_upwards [hnoM,hnoT,
    ae_im_approach_zero_of_renormalized μ a m hmrep,
    ae_im_approach_zero_of_renormalized ν d t htrep,
    ae_im_approach_pos_of_renormalized μ a m hmrep,
    ae_im_approach_pos_of_renormalized ν d t htrep]
    with E hnoM hnoT hzM hzT hpM hpT
  let z := spectralApproach E
  have hzp (n : ℕ) : 0 < (z n).im := spectralApproach_im_pos E n
  have hid (n : ℕ) :
      (t (z n)).im=‖t (z n)‖^2*(m (z n)).im ∧
      (m (z n)).im=‖(b : ℂ)-m (z n)‖^2*(t (z n)).im := by
    have hd : (b : ℂ)-m (z n) ≠ 0 := by
      intro he
      have hi := congrArg Complex.im he
      simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,zero_sub,neg_eq_zero] at hi
      exact (ne_of_gt (hmp _ (hzp n))) hi
    have hh : t (z n)*((b : ℂ)-0-m (z n))=1 := by
      rw [hrec _ (hzp n), sub_zero]
      exact inv_mul_cancel₀ hd
    simpa only [Complex.zero_im, add_zero, sub_zero] using
      schur_im_identities b 0 (t (z n)) (m (z n)) hh
  constructor
  · intro hμ
    by_contra hν
    have htz := hzT (nonpos_iff_eq_zero.mp (le_of_not_gt hν))
    obtain ⟨c,hc,hmp'⟩ := hpM hμ
    have hd : Tendsto (fun n => ‖(b : ℂ)-m (z n)‖) atTop atTop := by
      apply tendsto_atTop_of_sq_mul_lower _ (fun n => (t (z n)).im)
        (fun _ => norm_nonneg _) (fun n => (htp _ (hzp n)).le) htz
      refine ⟨c,hc,?_⟩
      filter_upwards [hmp'] with n hn
      simpa only [← (hid n).2] using hn
    apply hnoM
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [hd.eventually_ge_atTop (‖(b : ℂ)‖+M)] with n hn
    change M ≤ ‖m (z n)‖
    have htri := norm_sub_le (b : ℂ) (m (z n))
    linarith
  · intro hν
    by_contra hμ
    have hmz := hzM (nonpos_iff_eq_zero.mp (le_of_not_gt hμ))
    obtain ⟨c,hc,htp'⟩ := hpT hν
    apply hnoT
    apply tendsto_atTop_of_sq_mul_lower (fun n => ‖t (z n)‖) (fun n => (m (z n)).im)
      (fun _ => norm_nonneg _) (fun n => (hmp _ (hzp n)).le) hmz
    refine ⟨c,hc,?_⟩
    filter_upwards [htp'] with n hn
    simpa only [← (hid n).1] using hn

end ACInstability.Spectral
