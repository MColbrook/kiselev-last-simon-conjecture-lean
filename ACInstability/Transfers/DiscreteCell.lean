module
public import ACInstability.Transfers.Metric
public import ACInstability.Bounds
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Uniform rotation error and power estimates for the actual discrete
one-barrier period, building toward both spectral conclusions. -/

public noncomputable section
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace
namespace ACInstability.Transfer

/-- The last-site barrier period with `n` free sites, so physical `q=n+1`. -/
@[expose] def discreteCell (E l : ℝ) (n : ℕ) : Mat2 :=
  ACInstability.discreteFree (E-l) * ACInstability.discreteFree E ^ n

/-- The genuine discrete cell in the fixed energy-dependent basis. -/
@[expose] def normalizedDiscreteCell (k l : ℝ) (n : ℕ) : Mat2 :=
  (ACInstability.discreteBasis k)⁻¹ * discreteCell (2*Real.cos k) l n *
    ACInstability.discreteBasis k

theorem normalizedDiscreteCell_eq (k l : ℝ) (n : ℕ) (hs : Real.sin k ≠ 0) :
    normalizedDiscreteCell k l n =
      ACInstability.shear (l/Real.sin k) * ACInstability.rotation (((n:ℝ)+1)*k) := by
  have hS : IsUnit (ACInstability.discreteBasis k).det := by
    rw [ACInstability.discreteBasis_det]
    exact isUnit_iff_ne_zero.mpr hs
  rw [normalizedDiscreteCell, discreteCell, mul_assoc,
    ACInstability.discrete_period_conjugacy k l n hs]
  simp only [← mul_assoc, Matrix.nonsing_inv_mul _ hS, one_mul]

/-- The rank-one shear error has norm at most its scalar magnitude. -/
theorem norm_shear_sub_one_le (a : ℝ) : ‖ACInstability.shear a - (1:Mat2)‖ ≤ |a| := by
  let A := ACInstability.shear a-(1:Mat2)
  change ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A‖ ≤ |a|
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro x
  have hvec : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A x =
      PiLp.single 2 (1:Fin 2) (a*(x 0)) := by
    change WithLp.toLp 2 (A *ᵥ x.ofLp) = PiLp.single 2 (1:Fin 2) (a*(x 0))
    ext i
    fin_cases i <;>
      simp [A, ACInstability.shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        PiLp.single_apply]
  rw [hvec, PiLp.norm_single, norm_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) (abs_nonneg a)

/-- Exact q-independent rotation error, before compact-energy uniformisation. -/
theorem discreteCell_rotation_error (k l : ℝ) (n : ℕ) (hs : Real.sin k ≠ 0) :
    ‖normalizedDiscreteCell k l n - ACInstability.rotation (((n:ℝ)+1)*k)‖ ≤
      |l/Real.sin k| := by
  rw [normalizedDiscreteCell_eq k l n hs]
  have hsub : ACInstability.shear (l/Real.sin k) * ACInstability.rotation (((n:ℝ)+1)*k) -
      ACInstability.rotation (((n:ℝ)+1)*k) =
      (ACInstability.shear (l/Real.sin k)-1) * ACInstability.rotation (((n:ℝ)+1)*k) := by
    rw [sub_mul, one_mul]
  rw [hsub, norm_mul_rotation]
  exact norm_shear_sub_one_le _

theorem normalizedDiscreteCell_det (k l : ℝ) (n : ℕ) (hs : Real.sin k ≠ 0) :
    (normalizedDiscreteCell k l n).det=1 := by
  rw [normalizedDiscreteCell_eq k l n hs, Matrix.det_mul, ACInstability.rotation_det]
  simp [ACInstability.shear, Matrix.det_fin_two_of]

/-- Quantified version of the paper's `1+C√λ` power bound, valid for either
model once its O(λ) rotation error has been proved. All constants and smallness
conditions are explicit, and every integer power is covered. -/
theorem small_rotation_power_bound (A : Mat2) (t C l : ℝ)
    (hdet : A.det=1) (hC : 0≤C) (hl : 0<l)
    (herr : ‖A-ACInstability.rotation t‖ ≤ C*l)
    (hs : Real.sqrt l ≤ |Real.sin t|) (hsmall : 4*C*Real.sqrt l ≤ 1) (r : ℤ) :
    ‖A^r‖ ≤ 1+4*C*Real.sqrt l := by
  have hsqrt : 0<Real.sqrt l := Real.sqrt_pos.mpr hl
  have hsinpos : 0 < |Real.sin t| := hsqrt.trans_le hs
  have hsin : Real.sin t ≠ 0 := abs_pos.mp hsinpos
  have hsquare := Real.sq_sqrt hl.le
  have hratio : 2*(C*l)/|Real.sin t| ≤ 2*C*Real.sqrt l := by
    apply (div_le_iff₀ hsinpos).2
    have hprod := mul_le_mul_of_nonneg_left hs (by positivity : 0≤2*C*Real.sqrt l)
    nlinarith
  have heta : 2*(C*l)/|Real.sin t| ≤ 1/2 := by nlinarith
  have heta0 : 0≤2*(C*l)/|Real.sin t| := by positivity
  have h := near_rotation_power_bound A t (C*l) hdet hsin herr (by linarith) r
  exact h.trans ((ACInstability.sqrt_metric_ratio_bound _ heta0 heta).trans (by linarith))

/-- The complete discrete stage-power bound with a uniform lower sine bound. -/
theorem discreteCell_power_bound (k l s : ℝ) (n : ℕ) (hs : 0<s)
    (hk : s≤|Real.sin k|) (hl : 0<l)
    (hphase : Real.sqrt l ≤ |Real.sin (((n:ℝ)+1)*k)|)
    (hsmall : 4*(1/s)*Real.sqrt l ≤ 1) (r : ℤ) :
    ‖(normalizedDiscreteCell k l n)^r‖ ≤ 1+4*(1/s)*Real.sqrt l := by
  have hk0 : Real.sin k ≠ 0 := abs_pos.mp (hs.trans_le hk)
  apply small_rotation_power_bound _ _ (1/s) l
    (normalizedDiscreteCell_det k l n hk0) (by positivity) hl _ hphase hsmall r
  calc
    ‖normalizedDiscreteCell k l n - ACInstability.rotation (((n:ℝ)+1)*k)‖ ≤
        |l/Real.sin k| := discreteCell_rotation_error k l n hk0
    _ = l/|Real.sin k| := by rw [abs_div, abs_of_pos hl]
    _ ≤ l/s := div_le_div_of_nonneg_left hl.le hs hk
    _ = (1/s)*l := by ring
end ACInstability.Transfer


