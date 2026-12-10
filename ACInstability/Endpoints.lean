module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public section
open scoped BigOperators
open MeasureTheory Filter
namespace ACInstability

/-- The arithmetic inequality used in the endpoint argument. -/
theorem relative_growth_sq_bound (M a b : ℝ) (h : M ≤ a * b) :
    2 * M ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- A large relative transfer on an adjacent pair forces a large endpoint sum.
Here `a l` represents the Euclidean norm of a transfer at endpoint `l`.
This purely arithmetic statement does not assert spectral consequences. -/
theorem endpoint_sum_bound (m : ℕ) (a : ℕ → ℝ) (M : ℝ)
    (growth : ∃ s, s < m ∧ M ≤ a s * a (s + 1)) :
    2 * M ≤ ∑ l ∈ Finset.range (m + 1), (a l) ^ 2 := by
  obtain ⟨s, hs, hg⟩ := growth
  have hpair : a s ^ 2 + a (s + 1) ^ 2 ≤
      ∑ l ∈ Finset.range (m + 1), (a l) ^ 2 := by
    have hsub : ({s, s + 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => sq_nonneg (a i))
    simpa [Nat.ne_of_lt (Nat.lt_succ_self s)] using hh
  exact (relative_growth_sq_bound M (a s) (a (s + 1)) hg).trans hpair

/-- The integrated endpoint estimate, with the uniform moment bound explicit.
This is the measure-theoretic core of Proposition 2.3, conditional on a
spectral-measure input that must be independently established. -/
theorem integrated_endpoint_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (m : ℕ) (f : ℕ → α → ℝ) (M C : ℝ)
    (hint : ∀ l ∈ Finset.range (m + 1), Integrable (fun e => (f l e) ^ 2) μ)
    (moment : ∀ l ∈ Finset.range (m + 1), ∫ e, (f l e) ^ 2 ∂μ ≤ C)
    (growth : ∀ e, ∃ s, s < m ∧ M ≤ f s e * f (s + 1) e) :
    2 * M * μ.real Set.univ ≤ (m + 1 : ℝ) * C := by
  have hsum : Integrable (fun e => ∑ l ∈ Finset.range (m + 1), (f l e) ^ 2) μ := by
    exact integrable_finsetSum _ hint
  have hpoint : ∀ e, 2 * M ≤ ∑ l ∈ Finset.range (m + 1), (f l e) ^ 2 :=
    fun e => endpoint_sum_bound m (fun l => f l e) M (growth e)
  have hle := integral_mono (integrable_const (2 * M)) hsum hpoint
  have hsle : (∑ l ∈ Finset.range (m + 1), ∫ e, (f l e) ^ 2 ∂μ) ≤
      (m + 1 : ℝ) * C := by
    calc
      _ ≤ ∑ _l ∈ Finset.range (m + 1), C := Finset.sum_le_sum moment
      _ = _ := by simp [nsmul_eq_mul]
  rw [integral_finsetSum _ hint] at hle
  simpa [integral_const, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
    using hle.trans hsle

/-- The final limiting step of the endpoint argument. -/
theorem zero_of_endpoint_estimates (mass C : ℝ) (hmass : 0 ≤ mass)
    (m : ℕ → ℕ) (M : ℕ → ℝ)
    (estimate : ∀ j, 2 * M j * mass ≤ ((m j : ℝ) + 1) * C)
    (growth : Tendsto (fun j => M j / ((m j : ℝ) + 1)) atTop atTop) :
    mass = 0 := by
  by_contra hne
  have hpos : 0 < mass := lt_of_le_of_ne hmass (Ne.symm hne)
  have hevent : ∀ᶠ j in atTop, C / (2 * mass) + 1 ≤ M j / ((m j : ℝ) + 1) :=
    (tendsto_atTop.1 growth) _
  obtain ⟨j, hj⟩ := hevent.exists
  have hden : 0 < (m j : ℝ) + 1 := by positivity
  have hupper : M j / ((m j : ℝ) + 1) ≤ C / (2 * mass) := by
    apply (div_le_div_iff₀ hden (by positivity : 0 < 2 * mass)).2
    nlinarith [estimate j]
  linarith

/-- A finite measure with uniformly bounded squared endpoint moments vanishes
when, at each energy and stage, one adjacent endpoint product is at least
`M j`, and `M j / (m j + 1)` tends to infinity. This is the complete abstract
measure argument used in Proposition 2.3. It does not construct a spectral
measure, identify an absolutely continuous support, or prove the transfer
matrix inverse-norm identity needed to apply its product hypothesis. -/
theorem measure_zero_of_endpoint_growth {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (m : ℕ → ℕ)
    (f : ℕ → ℕ → α → ℝ) (M : ℕ → ℝ) (C : ℝ)
    (hint : ∀ j l, l ∈ Finset.range (m j + 1) →
      Integrable (fun e => (f j l e) ^ 2) μ)
    (moment : ∀ j l, l ∈ Finset.range (m j + 1) →
      ∫ e, (f j l e) ^ 2 ∂μ ≤ C)
    (relative_growth : ∀ j e, ∃ s, s < m j ∧
      M j ≤ f j s e * f j (s + 1) e)
    (growth : Tendsto (fun j => M j / ((m j : ℝ) + 1)) atTop atTop) :
    μ = 0 := by
  have hmass : μ.real Set.univ = 0 := by
    apply zero_of_endpoint_estimates (μ.real Set.univ) C measureReal_nonneg m M
    · intro j
      simpa only [Nat.cast_add, Nat.cast_one] using
        integrated_endpoint_bound μ (m j) (f j) (M j) C
          (hint j) (moment j) (relative_growth j)
    · exact growth
  exact Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (μ := μ) (s := Set.univ)).mp hmass)

end ACInstability
