module
public import ACInstability.Spectral.EndpointCriterion
public import ACInstability.Spectral.EnergyExhaustion
public import ACInstability.Transfers.ContinuumStage

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open ACInstability.Transfer ACInstability.ContinuumTransfer
open scoped BigOperators Matrix.Norms.L2Operator
namespace ACInstability.Spectral

/-- The endpoint measure argument for the genuine continuum fundamental
matrix. Only integer spatial endpoints are needed for the construction. -/
theorem measure_null_of_eventual_continuum_endpoint_growth
    (u : ℕ → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] (I : Set ℝ) (hI : MeasurableSet I)
    (C : ℝ)
    (integrable : ∀ n : ℕ, Integrable (fun E => ‖transfer u E n‖^2) ν)
    (moment : ∀ n : ℕ, ∫ E, ‖transfer u E n‖^2 ∂ν≤C)
    (m : ℕ → ℕ) (M : ℕ → ℝ) (x : ℕ → ℕ → ℕ)
    (relativeGrowth : ∀ᶠ j in atTop, ∀ E∈I, ∃ s, s<m j ∧
      M j≤‖transfer u E (x j (s+1))*(transfer u E (x j s))⁻¹‖)
    (growth : Tendsto (fun j => M j/((m j:ℝ)+1)) atTop atTop) : ν I=0 := by
  let μ := ν.restrict I
  have hi (n : ℕ) : Integrable (fun E => ‖transfer u E n‖^2) μ :=
    (integrable n).mono_measure Measure.restrict_le_self
  have hm (n : ℕ) : ∫ E, ‖transfer u E n‖^2 ∂μ≤C :=
    (integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun E => sq_nonneg _) (integrable n)).trans (moment n)
  have hmass : μ.real univ=0 := by
    apply zero_of_eventual_endpoint_estimates (μ.real univ) C measureReal_nonneg m M _ growth
    filter_upwards [relativeGrowth] with j hj
    have hsum : Integrable (fun E => ∑ l∈Finset.range (m j+1),‖transfer u E (x j l)‖^2) μ :=
      integrable_finsetSum _ (fun l hl => hi _)
    have hpoint : ∀ᵐ E ∂μ, 2*M j≤∑ l∈Finset.range (m j+1),‖transfer u E (x j l)‖^2 := by
      filter_upwards [ae_restrict_mem hI] with E hEI
      obtain ⟨s,hs,hg⟩ := hj E hEI
      apply endpoint_sum_bound (m j) (fun l => ‖transfer u E (x j l)‖) (M j)
      refine ⟨s,hs,?_⟩
      have hnorm := norm_mul_le (transfer u E (x j (s+1))) ((transfer u E (x j s))⁻¹)
      rw [continuumTransfer_inverse_norm] at hnorm
      exact hg.trans (by nlinarith [hnorm])
    have hle := integral_mono_ae (integrable_const (2*M j)) hsum hpoint
    rw [integral_finsetSum _ (fun l hl => hi _)] at hle
    have hfin : (∑ l∈Finset.range (m j+1),∫ E,‖transfer u E (x j l)‖^2 ∂μ)≤((m j:ℝ)+1)*C := by
      calc
        _ ≤ ∑ _l∈Finset.range (m j+1), C := Finset.sum_le_sum (fun l hl => hm _)
        _ = _ := by simp [nsmul_eq_mul]
    simpa only [integral_const,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using hle.trans hfin
  have hμ : μ=0 := Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (μ:=μ) (s:=univ)).mp hmass)
  have hu := congrArg (fun ρ : Measure ℝ => ρ univ) hμ
  simpa [μ] using hu

/-- Actual continuum growth annihilates every AC moment measure, including
after a finite initial change such as a capped perturbation. -/
theorem continuum_moment_measure_positive_null_of_tail_eq
    (u : ℕ → ℝ) (N : ℕ)
    (hu : ∀ n, N≤n → u n=backgroundSite n+perturbationSite n)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hAC : ν≪(volume : Measure ℝ)) (C : ℝ)
    (integrable : ∀ n : ℕ, Integrable (fun E => ‖transfer u E n‖^2) ν)
    (moment : ∀ n : ℕ, ∫ E, ‖transfer u E n‖^2 ∂ν≤C) : ν (Ioi 0)=0 := by
  apply measure_positive_zero_of_continuum_gap_boxes ν hAC
  intro a b σ ε ha hab hσ hε hsine
  have hb : 0<b := ha.trans_le hab
  apply measure_null_of_eventual_continuum_endpoint_growth u ν (Icc (a+ε) b) measurableSet_Icc
    C integrable moment (fun t => stepCount (t+3))
    (fun t => Real.exp ((σ/(16*b))*(2:ℝ)^(t+3)))
    (fun t s => blockStart t+s*stepLength (t+3))
    (eventually_continuum_block_relative_growth_tail_eq u N hu a b σ ε ha hab hσ hε hsine)
  simpa only [Function.comp_def] using
    (exponential_growth_div_endpoints_tendsto_atTop_general (σ/(16*b)) (by positivity)).comp
      (tendsto_add_atTop_nat 3)
end ACInstability.Spectral
