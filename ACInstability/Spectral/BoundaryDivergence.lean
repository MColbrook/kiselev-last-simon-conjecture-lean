module
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Boundary uniqueness from the harmonic mean of the logarithm and Fatou's
lemma. This is used to exclude divergence on a set of positive Lebesgue
measure for the genuine Weyl transform, without assuming boundary limits. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace ACInstability.Spectral

/-- Uniformly bounded integrals of nonnegative functions exclude pointwise
divergence to infinity almost everywhere. -/
theorem ae_not_tendsto_atTop_of_integral_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : ℕ → α → ℝ) (C : ℝ)
    (hF : ∀ n, Integrable (F n) μ)
    (hpos : ∀ n, 0 ≤ᵐ[μ] F n)
    (hbound : ∀ n, ∫ x, F n x ∂μ ≤ C) :
    ∀ᵐ x ∂μ, ¬ Tendsto (fun n => F n x) atTop atTop := by
  let G : ℕ → α → ℝ≥0∞ := fun n x => ENNReal.ofReal (F n x)
  have hG : ∀ n, AEMeasurable (G n) μ := fun n =>
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hF n).aemeasurable
  have hb : ∀ n, ∫⁻ x, G n x ∂μ ≤ ENNReal.ofReal C := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hF n) (hpos n)]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hlim : ∫⁻ x, liminf (fun n => G n x) atTop ∂μ ≤ ENNReal.ofReal C :=
    (lintegral_liminf_le' hG).trans
      (liminf_le_of_frequently_le' (Filter.Eventually.of_forall hb).frequently)
  have hfinite := ae_lt_top' (AEMeasurable.liminf hG)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim)
  filter_upwards [hfinite] with x hx hdiv
  have ht := (ENNReal.tendsto_ofReal_atTop.comp hdiv).liminf_eq
  exact (ne_of_lt hx) ht

/-- A zero-free bounded analytic function in the disk cannot tend to zero
along the same sequence of concentric circles at a positive-measure set of
angles. No existence of general boundary values is assumed. -/
theorem ae_not_tendsto_zero_of_analytic_nonzero_bounded
    (f : ℂ → ℂ) (C : ℝ)
    (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hne : ∀ z ∈ ball (0:ℂ) 1, f z ≠ 0)
    (hC : 0<C) (hbound : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ C)
    (r : ℕ → ℝ) (hr : ∀ n, |r n|<1) :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 (2*Real.pi)),
      ¬ Tendsto (fun n => f (circleMap 0 (r n) θ)) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))
  let F : ℕ → ℝ → ℝ := fun n θ => Real.log C - Real.log ‖f (circleMap 0 (r n) θ)‖
  have hcircle (n : ℕ) (θ : ℝ) : circleMap 0 (r n) θ ∈ ball (0:ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_circleMap_zero] using hr n
  have hsub (n : ℕ) : closedBall (0:ℂ) |r n| ⊆ ball (0:ℂ) 1 := by
    intro z hz
    exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (hr n))
  have hlog (n : ℕ) : CircleIntegrable (fun z => Real.log ‖f z‖) 0 (r n) := by
    apply ContinuousOn.circleIntegrable'
    apply ContinuousOn.mono _ sphere_subset_closedBall
    exact ((hf.mono (hsub n)).continuousOn.norm).log
      (fun z hz => norm_ne_zero_iff.mpr (hne z (hsub n hz)))
  have hi (n : ℕ) : Integrable (F n) μ := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
      ((circleIntegrable_const (Real.log C) 0 (r n)).sub (hlog n))
  have hp (n : ℕ) : 0 ≤ᵐ[μ] F n := by
    exact Filter.Eventually.of_forall (fun θ => sub_nonneg.mpr
      (Real.log_le_log (norm_pos_iff.mpr (hne _ (hcircle n θ)))
        (hbound _ (hcircle n θ))))
  have hm (n : ℕ) :
      ∫ θ, F n θ ∂μ = (2*Real.pi)*(Real.log C-Real.log ‖f 0‖) := by
    have hmean := (hf.mono (hsub n)).circleAverage_log_norm_of_ne_zero
      (fun z hz => hne z (hsub n hz))
    have hav := Real.circleAverage_sub
      (circleIntegrable_const (Real.log C) 0 (r n)) (hlog n)
    rw [Real.circleAverage_const, hmean, Real.circleAverage_def, smul_eq_mul] at hav
    have hpi : 2*Real.pi ≠ 0 := by positivity
    have ht := congrArg (fun x : ℝ => (2*Real.pi)*x) hav
    rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at ht
    change (∫ θ in 0..2*Real.pi, Real.log C-Real.log ‖f (circleMap 0 (r n) θ)‖) = _ at ht
    rw [intervalIntegral.integral_of_le (by positivity)] at ht
    exact ht
  have ha := ae_not_tendsto_atTop_of_integral_bound F
    ((2*Real.pi)*(Real.log C-Real.log ‖f 0‖)) hi hp (fun n => (hm n).le)
  filter_upwards [ha] with θ hθ ht
  have hn : Tendsto (fun n => ‖f (circleMap 0 (r n) θ)‖) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [norm_zero] using ht.norm, ?_⟩
    exact Filter.Eventually.of_forall (fun n =>
      norm_ne_zero_iff.mpr (hne _ (hcircle n θ)))
  have hl := Real.tendsto_log_nhdsNE_zero.comp hn
  apply hθ
  exact tendsto_atTop.2 (fun a => (tendsto_atBot.1 hl (Real.log C-a)).mono
    (fun n hn => by
      change Real.log ‖f (circleMap 0 (r n) θ)‖ ≤ Real.log C-a at hn
      dsimp [F]
      linarith))

end ACInstability.Spectral
