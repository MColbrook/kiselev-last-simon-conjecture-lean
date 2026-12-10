module
public import ACInstability.Spectral.EndpointCriterion
public import ACInstability.Transfers.Metric

/-! The measure-theoretic endpoint argument for arbitrary real spatial
endpoints. This supporting lemma displays its moment and inverse-norm inputs;
the final actual general Schrödinger proposition supplies both by proved
theorems. Norms here are the genuine Euclidean operator norms. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace ACInstability.Spectral

theorem measure_null_of_eventual_real_endpoint_growth
    (T : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (I : Set ℝ) (hI : MeasurableSet I) (C : ℝ)
    (integrable : ∀ x : ℝ,0≤x → IntegrableOn (fun E => ‖T E x‖^2) I ν)
    (moment : ∀ x : ℝ,0≤x → (∫ E in I,‖T E x‖^2 ∂ν)≤C)
    (inverseNorm : ∀ E x : ℝ,0≤x → ‖(T E x)⁻¹‖=‖T E x‖)
    (m : ℕ → ℕ) (M : ℕ → ℝ) (x : ℕ → ℕ → ℝ)
    (nonnegative : ∀ j l : ℕ,l≤m j → 0≤x j l)
    (relativeGrowth : ∀ᶠ j in atTop,∀ E∈I,∃ s,s<m j ∧
      M j≤‖T E (x j (s+1))*(T E (x j s))⁻¹‖)
    (growth : Tendsto (fun j => M j/((m j : ℝ)+1)) atTop atTop) : ν I=0 := by
  let μ := ν.restrict I
  have hi (j l : ℕ) (hl : l≤m j) :
      Integrable (fun E => ‖T E (x j l)‖^2) μ :=
    integrable (x j l) (nonnegative j l hl)
  have hm (j l : ℕ) (hl : l≤m j) :
      (∫ E,‖T E (x j l)‖^2 ∂μ)≤C :=
    moment (x j l) (nonnegative j l hl)
  have hmass : μ.real univ=0 := by
    apply zero_of_eventual_endpoint_estimates (μ.real univ) C measureReal_nonneg m M _ growth
    filter_upwards [relativeGrowth] with j hj
    have hsum : Integrable
        (fun E => ∑ l∈Finset.range (m j+1),‖T E (x j l)‖^2) μ :=
      integrable_finsetSum _ (fun l hl => hi j l (by simpa using Finset.mem_range.mp hl))
    have hpoint : ∀ᵐ E ∂μ,
        2*M j≤∑ l∈Finset.range (m j+1),‖T E (x j l)‖^2 := by
      filter_upwards [ae_restrict_mem hI] with E hEI
      obtain ⟨s,hs,hg⟩ := hj E hEI
      apply endpoint_sum_bound (m j) (fun l => ‖T E (x j l)‖) (M j)
      refine ⟨s,hs,?_⟩
      have hnorm := norm_mul_le (T E (x j (s+1))) ((T E (x j s))⁻¹)
      rw [inverseNorm E (x j s) (nonnegative j s hs.le)] at hnorm
      exact hg.trans (by nlinarith [hnorm])
    have hle := integral_mono_ae (integrable_const (2*M j)) hsum hpoint
    rw [integral_finsetSum _
      (fun l hl => hi j l (by simpa using Finset.mem_range.mp hl))] at hle
    have hfin : (∑ l∈Finset.range (m j+1),∫ E,‖T E (x j l)‖^2 ∂μ)≤
        ((m j : ℝ)+1)*C := by
      calc
        _ ≤ ∑ _l∈Finset.range (m j+1),C :=
          Finset.sum_le_sum (fun l hl => hm j l (by simpa using Finset.mem_range.mp hl))
        _ = _ := by simp [nsmul_eq_mul]
    simpa only [integral_const,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]
      using hle.trans hfin
  have hμ : μ=0 := Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (μ:=μ) (s:=univ)).mp hmass)
  have hu := congrArg (fun ρ : Measure ℝ => ρ univ) hμ
  simpa [μ] using hu

end ACInstability.Spectral
