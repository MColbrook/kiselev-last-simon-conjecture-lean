module
public import ACInstability.Spectral.TransferMoment
public import ACInstability.Transfers.Euclidean
public import ACInstability.Endpoints

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open ACInstability.Transfer
open scoped BigOperators BoundedContinuousFunction Matrix.Norms.L2Operator
namespace ACInstability.Spectral

theorem zero_of_eventual_endpoint_estimates (mass C : ℝ) (hmass : 0≤mass)
    (m : ℕ → ℕ) (M : ℕ → ℝ)
    (estimate : ∀ᶠ j in atTop, 2*M j*mass≤((m j:ℝ)+1)*C)
    (growth : Tendsto (fun j => M j/((m j:ℝ)+1)) atTop atTop) : mass=0 := by
  by_contra hn
  have hp : 0<mass := lt_of_le_of_ne hmass (Ne.symm hn)
  have he := tendsto_atTop.1 growth (C/(2*mass)+1)
  obtain ⟨j,hj,hje⟩ := (estimate.and he).exists
  have hu : M j/((m j:ℝ)+1)≤C/(2*mass) := by
    apply (div_le_div_iff₀ (by positivity : 0<(m j:ℝ)+1) (by positivity : 0<2*mass)).mpr
    nlinarith
  linarith

/-- The paper's endpoint criterion for the actual Jacobi operator and actual
absolutely continuous spectral support. All spectral-measure inputs are
proved by `commonACMeasure_transfer_moment`, not assumed. -/
theorem discreteACSupport_null_of_eventual_endpoint_growth
    (v : ℕ →ᵇ ℝ) (I : Set ℝ) (hI : MeasurableSet I)
    (m : ℕ → ℕ) (M : ℕ → ℝ) (x : ℕ → ℕ → ℕ)
    (relativeGrowth : ∀ᶠ j in atTop, ∀ E∈I, ∃ s, s<m j ∧
      M j≤‖discreteTransfer v E (x j (s+1))*(discreteTransfer v E (x j s))⁻¹‖)
    (growth : Tendsto (fun j => M j/((m j:ℝ)+1)) atTop atTop) :
    volume (I∩discreteACSupport v)=0 := by
  let μ := (commonACMeasure v).restrict I
  have hi (n : ℕ) : Integrable (fun E => ‖discreteTransfer v E n‖^2) μ :=
    (commonACMeasure_transfer_integrable v n).mono_measure Measure.restrict_le_self
  have hm (n : ℕ) : ∫ E, ‖discreteTransfer v E n‖^2 ∂μ≤4 := by
    exact (integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun E => sq_nonneg _)
      (commonACMeasure_transfer_integrable v n)).trans (commonACMeasure_transfer_moment v n)
  have hmass : μ.real univ=0 := by
    apply zero_of_eventual_endpoint_estimates (μ.real univ) 4 measureReal_nonneg m M _ growth
    filter_upwards [relativeGrowth] with j hj
    have hsum : Integrable (fun E => ∑ l∈Finset.range (m j+1),
        ‖discreteTransfer v E (x j l)‖^2) μ :=
      integrable_finsetSum _ (fun l hl => hi _)
    have hpoint : ∀ᵐ E ∂μ, 2*M j≤∑ l∈Finset.range (m j+1),
        ‖discreteTransfer v E (x j l)‖^2 := by
      filter_upwards [ae_restrict_mem hI] with E hEI
      obtain ⟨s,hs,hg⟩ := hj E hEI
      apply endpoint_sum_bound (m j) (fun l => ‖discreteTransfer v E (x j l)‖) (M j)
      refine ⟨s,hs,?_⟩
      have hnorm := norm_mul_le (discreteTransfer v E (x j (s+1)))
        ((discreteTransfer v E (x j s))⁻¹)
      rw [norm_inverse_of_det_one _ (discreteTransfer_det v E (x j s))] at hnorm
      exact hg.trans (by nlinarith [hnorm])
    have hle := integral_mono_ae (integrable_const (2*M j)) hsum hpoint
    rw [integral_finsetSum _ (fun l hl => hi _)] at hle
    have hfin : (∑ l∈Finset.range (m j+1), ∫ E, ‖discreteTransfer v E (x j l)‖^2 ∂μ)≤
        ((m j:ℝ)+1)*4 := by
      calc
        _ ≤ ∑ _l∈Finset.range (m j+1), (4:ℝ) := Finset.sum_le_sum (fun l hl => hm _)
        _ = _ := by simp [nsmul_eq_mul]
    simpa only [integral_const, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hle.trans hfin
  have hμ : μ=0 := Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (μ:=μ) (s:=univ)).mp hmass)
  apply (commonACMeasure_null_iff v I).mp
  have hu := congrArg (fun ρ : Measure ℝ => ρ univ) hμ
  simpa [μ] using hu
end ACInstability.Spectral
