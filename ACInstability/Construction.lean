module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Exact arithmetic for the parameters of Colbrook, Section 4, equations
`eq:parameters`, `eq:amplitude`, and the block mass identities.

The declarations in this module concern the explicit parameters and finite
block costs. They do not identify an absolutely continuous spectral measure.
Arithmetic automation (`ring`, `norm_num`, `positivity`, `omega`) produces Lean
proof terms; no native-execution decision procedure is used.
-/

public section

noncomputable section

namespace ACInstability

/-- The integer period length `q_j = 2^(j²)`. -/
@[expose] def period (j : ℕ) : ℕ := 2 ^ (j * j)

/-- The integer number `m_j = 4^j` of steps, and of periods per step. -/
@[expose] def stepCount (j : ℕ) : ℕ := 4 ^ j

/-- The height `λ_j = 2^(-j)` of the one-unit background barrier. -/
@[expose] def barrierHeight (j : ℕ) : ℝ := 1 / (2 : ℝ) ^ j

/-- The integer length `L_j = m_j q_j` of a perturbation step. -/
@[expose] def stepLength (j : ℕ) : ℕ := stepCount j * period j

/-- The drop `d_j = j/(m_j q_j)` between successive perturbation steps. -/
@[expose] def stepDrop (j : ℕ) : ℝ := (j : ℝ) / (stepLength j : ℝ)

/-- The largest value `h_j = j/q_j` of the perturbation on block `j`. -/
@[expose] def height (j : ℕ) : ℝ := (j : ℝ) / (period j : ℝ)

@[simp] theorem period_pos (j : ℕ) : 0 < period j := by
  unfold period
  positivity

@[simp] theorem stepCount_pos (j : ℕ) : 0 < stepCount j := by
  unfold stepCount
  positivity

@[simp] theorem stepLength_pos (j : ℕ) : 0 < stepLength j := by
  unfold stepLength
  exact Nat.mul_pos (stepCount_pos j) (period_pos j)

theorem barrierHeight_pos (j : ℕ) : 0 < barrierHeight j := by
  unfold barrierHeight
  positivity

theorem stepDrop_nonneg (j : ℕ) : 0 ≤ stepDrop j := by
  unfold stepDrop
  positivity

theorem height_nonneg (j : ℕ) : 0 ≤ height j := by
  unfold height
  positivity

/-- The integer identity used to compare the last step of a block with the next. -/
theorem period_succ (j : ℕ) : period (j + 1) = 2 * stepCount j * period j := by
  unfold period stepCount
  rw [show (j + 1) * (j + 1) = 1 + 2 * j + j * j by ring]
  simp only [pow_add, pow_mul, pow_one]
  norm_num

/-- Equation `eq:amplitude`; cancellation is justified by positive lengths. -/
theorem stepCount_mul_stepDrop (j : ℕ) :
    (stepCount j : ℝ) * stepDrop j = height j := by
  have hm : (stepCount j : ℝ) ≠ 0 := by exact_mod_cast (stepCount_pos j).ne'
  have hq : (period j : ℝ) ≠ 0 := by exact_mod_cast (period_pos j).ne'
  unfold stepDrop stepLength height
  push_cast
  field_simp

/-- An exact expression for the final value on a block. -/
theorem stepDrop_eq_next_period (j : ℕ) :
    stepDrop j = 2 * (j : ℝ) / (period (j + 1) : ℝ) := by
  have hm : (stepCount j : ℝ) ≠ 0 := by exact_mod_cast (stepCount_pos j).ne'
  have hq : (period j : ℝ) ≠ 0 := by exact_mod_cast (period_pos j).ne'
  rw [period_succ]
  unfold stepDrop stepLength
  push_cast
  field_simp

/-- The cross-block monotonicity inequality; it already holds for `j ≥ 1`. -/
theorem next_height_le_stepDrop (j : ℕ) (hj : 1 ≤ j) :
    height (j + 1) ≤ stepDrop j := by
  rw [stepDrop_eq_next_period]
  unfold height
  apply (div_le_div_iff_of_pos_right
    (by exact_mod_cast period_pos (j + 1) : (0 : ℝ) < period (j + 1))).2
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  push_cast
  linarith

/-- For physical step indices `0 ≤ s < m_j` the step lies between zero and
`h_j`. The natural subtraction extends this statement by zero for `s ≥ m_j`. -/
theorem step_value_bounds (j s : ℕ) :
    0 ≤ ((stepCount j - s : ℕ) : ℝ) * stepDrop j ∧
      ((stepCount j - s : ℕ) : ℝ) * stepDrop j ≤ height j := by
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (stepDrop_nonneg j)
  · rw [← stepCount_mul_stepDrop]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.sub_le (stepCount j) s) (stepDrop_nonneg j)

/-- One step length times its decrement is precisely the block index. -/
theorem stepLength_mul_stepDrop (j : ℕ) :
    (stepLength j : ℝ) * stepDrop j = j := by
  have hL : (stepLength j : ℝ) ≠ 0 := by exact_mod_cast (stepLength_pos j).ne'
  unfold stepDrop
  field_simp

/-- The exact parameter product giving hyperbolic growth in the paper. -/
theorem stepCount_mul_barrierHeight (j : ℕ) :
    (stepCount j : ℝ) * barrierHeight j = (2 : ℝ) ^ j := by
  unfold stepCount barrierHeight
  push_cast
  have hpow : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
    rw [← mul_pow]
    norm_num
  rw [hpow]
  have htwo : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp

/-- The parameter identity `m_j² λ_j² = 4^j` corresponding to the paper's
background squared cost. The identity alone does not calculate an integral. -/
theorem background_squared_block_cost (j : ℕ) :
    (stepCount j : ℝ) ^ 2 * barrierHeight j ^ 2 = (4 : ℝ) ^ j := by
  rw [← mul_pow, stepCount_mul_barrierHeight]
  rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
  norm_num

/-- A direct finite-sum version of the arithmetic-series formula over the reals. -/
theorem sum_step_indices (m : ℕ) :
    (∑ s ∈ Finset.range m, ((s : ℝ) + 1)) = (m : ℝ) * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The finite weighted sum corresponding to all constant perturbation steps
in one block, enumerated from the smallest to the largest height. The actual
identification with a potential's integral or lattice sum is separate. -/
theorem perturbation_block_mass (j : ℕ) :
    (stepLength j : ℝ) *
        (∑ s ∈ Finset.range (stepCount j), ((s : ℝ) + 1) * stepDrop j) =
      (j : ℝ) * stepCount j * (stepCount j + 1) / 2 := by
  rw [← Finset.sum_mul, sum_step_indices]
  have hL := stepLength_mul_stepDrop j
  calc
    (stepLength j : ℝ) *
        ((stepCount j : ℝ) * (stepCount j + 1) / 2 * stepDrop j) =
        ((stepLength j : ℝ) * stepDrop j) *
          (stepCount j : ℝ) * (stepCount j + 1) / 2 := by ring
    _ = _ := by rw [hL]

/-- The first-block perturbation height is the exact rational `3/512`. -/
theorem height_three : height 3 = 3 / 512 := by
  norm_num [height, period]

/-- The right side of `eq:lp-cost`, with an arbitrary real exponent. -/
@[expose] def lpCost (p : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) ^ p * (16 : ℝ) ^ j * (2 : ℝ) ^ (-(p - 1) * (j : ℝ) ^ 2)

theorem lpCost_nonneg (p : ℝ) (j : ℕ) : 0 ≤ lpCost p j := by
  unfold lpCost
  positivity

/-- The elementary bound obtained by multiplying the block length by its
maximal perturbation value to the power `p`. -/
@[expose] def blockBudget (p : ℝ) (j : ℕ) : ℝ :=
  (stepCount j : ℝ) ^ 2 * (period j : ℝ) * height j ^ p

/-- The algebraic equality of the two right-hand expressions in `eq:lp-cost`.
It is valid for every real exponent, independently of series convergence. -/
theorem blockBudget_eq_lpCost (p : ℝ) (j : ℕ) : blockBudget p j = lpCost p j := by
  unfold blockBudget height stepCount period lpCost
  push_cast
  rw [Real.div_rpow (by positivity) (by positivity)]
  have h16 : ((4 : ℝ) ^ j) ^ 2 = (16 : ℝ) ^ j := by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
    norm_num
  have hden : ((2 : ℝ) ^ (j * j)) ^ p = (2 : ℝ) ^ ((j : ℝ) ^ 2 * p) := by
    rw [← Real.rpow_natCast_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hfrac : (2 : ℝ) ^ (j * j) / ((2 : ℝ) ^ (j * j)) ^ p =
      (2 : ℝ) ^ (-(p - 1) * (j : ℝ) ^ 2) := by
    rw [hden, ← Real.rpow_natCast (2 : ℝ) (j * j),
      ← Real.rpow_sub (by norm_num)]
    congr 1
    push_cast
    ring
  calc
    ((4 : ℝ) ^ j) ^ 2 * (2 : ℝ) ^ (j * j) *
        ((j : ℝ) ^ p / ((2 : ℝ) ^ (j * j)) ^ p) =
        (j : ℝ) ^ p * (16 : ℝ) ^ j *
          ((2 : ℝ) ^ (j * j) / ((2 : ℝ) ^ (j * j)) ^ p) := by rw [h16]; ring
    _ = _ := by rw [hfrac]

/-- A finite block's weighted real-power sum is bounded by `eq:lp-cost`.
This is the sum over physical step heights `(m_j-s)d_j`; identifying it with
an actual continuum integral or lattice potential requires a separate proof. -/
theorem finite_step_cost_le_budget (p : ℝ) (hp : 0 ≤ p) (j : ℕ) :
    (stepLength j : ℝ) *
        (∑ s ∈ Finset.range (stepCount j),
          (((stepCount j - s : ℕ) : ℝ) * stepDrop j) ^ p) ≤ lpCost p j := by
  rw [← blockBudget_eq_lpCost]
  calc
    _ ≤ (stepLength j : ℝ) *
        (∑ _s ∈ Finset.range (stepCount j), height j ^ p) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun s _ =>
        Real.rpow_le_rpow (step_value_bounds j s).1 (step_value_bounds j s).2 hp
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      unfold blockBudget stepLength
      push_cast
      ring

/-- The exact Gaussian upper-budget series in the paper converges for every
real `p > 1`. This parameter-budget series bounds the actual potential
integrals through the PotentialsLp lemmas. Its tail is compared with
Mathlib's checked exponential series `Real.summable_exp_neg_nat`. -/
theorem lpCost_summable (p : ℝ) (hp : 1 < p) : Summable (lpCost p) := by
  let c := (p - 1) * Real.log 2
  have hc : 0 < c := mul_pos (sub_pos.mpr hp) (Real.log_pos (by norm_num))
  refine Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat ?_
  have hnat : Filter.Tendsto (fun j : ℕ => (j : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually_ge_atTop 1,
    hnat.eventually_ge_atTop ((p + Real.log 16 + 1) / c)] with j hj hlarge
  have hjpos : (0 : ℝ) < j := lt_of_lt_of_le zero_lt_one hj
  have hlog : Real.log (j : ℝ) ≤ j :=
    (Real.log_le_sub_one_of_pos hjpos).trans (by linarith)
  have hlogp : Real.log (j : ℝ) * p ≤ (j : ℝ) * p :=
    mul_le_mul_of_nonneg_right hlog (by linarith)
  have hlarge' : p + Real.log 16 + 1 ≤ (j : ℝ) * c :=
    (div_le_iff₀ hc).mp hlarge
  have hquadratic := mul_le_mul_of_nonneg_right hlarge' hjpos.le
  have h16 : (16 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 16) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [Real.norm_eq_abs, abs_of_nonneg (lpCost_nonneg p j)]
  unfold lpCost
  rw [Real.rpow_def_of_pos hjpos, h16,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp [c] at hquadratic
  nlinarith

/-- The finite real-power step costs themselves are summable for every real
`p > 1`, by the exact parameter budget and a nonnegative comparison. -/
theorem finite_step_cost_summable (p : ℝ) (hp : 1 < p) :
    Summable (fun j : ℕ => (stepLength j : ℝ) *
      (∑ s ∈ Finset.range (stepCount j),
        (((stepCount j - s : ℕ) : ℝ) * stepDrop j) ^ p)) := by
  apply (lpCost_summable p hp).of_nonneg_of_le
  · intro j
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun s _ =>
      Real.rpow_nonneg (step_value_bounds j s).1 p)
  · exact finite_step_cost_le_budget p (by linarith)

/-- The barrier heights tend to zero. -/
theorem barrierHeight_tendsto_zero :
    Filter.Tendsto barrierHeight Filter.atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  change Filter.Tendsto (fun j : ℕ => (1 : ℝ) / 2 ^ j) Filter.atTop (nhds 0)
  simpa only [one_div_pow] using h

/-- The maximal perturbation block heights `j/2^(j²)` tend to zero. -/
theorem height_tendsto_zero :
    Filter.Tendsto height Filter.atTop (nhds 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  simp only [pow_one] at h
  apply squeeze_zero height_nonneg _ h
  intro j
  unfold height period
  push_cast
  have hexp : j ≤ j * j := Nat.le_mul_self j
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg j) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hexp)

/-- The phase step, divided by the barrier height, tends to zero:
`(j/4^j)/λ_j = j/2^j → 0`. -/
theorem phase_step_relative_tendsto_zero :
    Filter.Tendsto (fun j : ℕ => ((j : ℝ) / (stepCount j : ℝ)) / barrierHeight j)
      Filter.atTop (nhds 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  convert h using 1
  ext j
  simp only [pow_one]
  unfold stepCount barrierHeight
  push_cast
  have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  have htwo : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp

end ACInstability
