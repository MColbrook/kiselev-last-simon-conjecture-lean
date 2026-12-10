module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Kernel-proved quantitative inequalities used by the paper's estimates.
All constants are exact rationals. The proofs reuse Mathlib's trigonometric
bounds and ordered-field arithmetic; they use no native-execution oracle. -/

public section
namespace ACInstability

/-- The lower bound on `cos² δ` used in the gap argument. -/
theorem cos_sq_lower (d : ℝ) : 1-d^2 ≤ (Real.cos d)^2 := by
  nlinarith [Real.sin_sq_le_sq (x := d), Real.sin_sq_add_cos_sq d]

/-- An explicit choice of the small-gap constants: if `x=A λ²≤1` and
`δ²≤x/4`, the squared discriminant exceeds `1+x/2`. -/
theorem gap_margin (x d D : ℝ) (hx : 0 ≤ x) (hsmall : x ≤ 1)
    (hd : d^2 ≤ x/4) (hD : (1+x)*(1-d^2) ≤ D^2) :
    1+x/2 ≤ D^2 := by
  have hp := mul_nonneg (by linarith : 0 ≤ 1+x) (by linarith : 0 ≤ x/4-d^2)
  have hq := mul_nonneg hx (by linarith : 0 ≤ 1-x)
  nlinarith

/-- The elementary comparison converting the metric bound to `1+O(η)`.
The range is explicit rather than an unspecified smallness assumption. -/
theorem sqrt_metric_ratio_bound (e : ℝ) (he : 0 ≤ e) (hsmall : e ≤ 1/2) :
    Real.sqrt ((1+e)/(1-e)) ≤ 1+2*e := by
  have hden : 0 < 1-e := by linarith
  have he2 : 0 ≤ 1-2*e^2 := by nlinarith
  have hprod := mul_nonneg he he2
  apply (Real.sqrt_le_iff).2
  constructor
  · positivity
  · apply (div_le_iff₀ hden).2
    nlinarith

/-- An exact numeric bound for the first block, checked by `norm_num`. -/
theorem first_height_small : (0 : ℝ) < 3/512 ∧ (3:ℝ)/512 < 1/100 := by
  norm_num

end ACInstability
