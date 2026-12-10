module
public import ACInstability.Transfers.Euclidean
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ZPow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Complete preserved-metric estimate from Lemma 3.1 of the supplied paper.
All norms are the induced Euclidean operator norm, all integer powers are
covered, and the determinant/sine/smallness hypotheses are explicit. -/

public noncomputable section
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace ACInstability.Transfer

/-- The symmetric undivided invariant metric `-J(N-tr(N)I/2)`. -/
@[expose] def metricCore (A : Mat2) : Mat2 :=
  ACInstability.invariantForm (A 0 0) (A 0 1) (A 1 0) (A 1 1)

/-- The paper's metric `-J(N-tr(N)I/2)/sin θ`. -/
@[expose] def metricMatrix (A : Mat2) (t : ℝ) : Mat2 :=
  (Real.sin t)⁻¹ • metricCore A

/-- The real quadratic form represented by a matrix in Euclidean coordinates. -/
@[expose] def quadraticForm (G : Mat2) (x : Plane) : ℝ :=
  inner ℝ x (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) G x)

theorem metricCore_formula (A : Mat2) :
    metricCore A = (-quarterTurn) * (A - (Matrix.trace A/2) • (1:Mat2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metricCore, ACInstability.invariantForm, quarterTurn, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  all_goals ring

theorem norm_metricCore (A : Mat2) : ‖metricCore A‖ ≤ 2*‖A‖ := by
  rw [metricCore_formula, neg_mul, norm_neg,
    CStarRing.norm_mem_unitary_mul _ quarterTurn_unitary]
  calc
    ‖A - (Matrix.trace A/2) • (1:Mat2)‖ ≤
        ‖A‖ + ‖(Matrix.trace A/2) • (1:Mat2)‖ := norm_sub_le _ _
    _ = ‖A‖ + |Matrix.trace A/2| := by simp [norm_smul, Real.norm_eq_abs, abs_div]
    _ ≤ 2*‖A‖ := by linarith [half_trace_abs_le_norm A]

theorem metricCore_rotation_difference (A : Mat2) (t : ℝ) :
    metricCore A - Real.sin t • (1:Mat2) = metricCore (A-ACInstability.rotation t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metricCore, ACInstability.invariantForm, ACInstability.rotation]
  all_goals ring

theorem metricMatrix_close (A : Mat2) (t e : ℝ) (hs : Real.sin t ≠ 0)
    (hclose : ‖A-ACInstability.rotation t‖ ≤ e) :
    ‖metricMatrix A t - (1:Mat2)‖ ≤ 2*e/|Real.sin t| := by
  have hrewrite : metricMatrix A t - (1:Mat2) =
      (Real.sin t)⁻¹ • (metricCore A - Real.sin t • (1:Mat2)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rfl
  rw [hrewrite, metricCore_rotation_difference, norm_smul, Real.norm_eq_abs, abs_inv]
  calc
    |Real.sin t|⁻¹ * ‖metricCore (A-ACInstability.rotation t)‖ ≤
        |Real.sin t|⁻¹ * (2*‖A-ACInstability.rotation t‖) :=
      mul_le_mul_of_nonneg_left (norm_metricCore _) (by positivity)
    _ ≤ |Real.sin t|⁻¹ * (2*e) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hclose (by norm_num)) (by positivity)
    _ = _ := by ring

theorem metricCore_preserved (A : Mat2) (hdet : A.det=1) :
    A.transpose * metricCore A * A = metricCore A := by
  have ha : (!![A 0 0,A 0 1;A 1 0,A 1 1] : Mat2)=A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h := ACInstability.invariantForm_preserved (A 0 0) (A 0 1) (A 1 0) (A 1 1)
    (by simpa only [Matrix.det_fin_two] using hdet)
  simpa only [ha, metricCore] using h

theorem metricMatrix_preserved (A : Mat2) (t : ℝ) (hdet : A.det=1) :
    A.transpose * metricMatrix A t * A = metricMatrix A t := by
  simp only [metricMatrix, mul_smul_comm, smul_mul_assoc, metricCore_preserved A hdet]

theorem quadraticForm_conjugate (G A : Mat2) (x : Plane) :
    quadraticForm G (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A x) =
      quadraticForm (A.transpose*G*A) x := by
  have hstar : A.transpose = star A := by
    ext i j
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  simp only [quadraticForm, hstar, map_mul, map_star, mul_apply_eq_comp]
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

theorem quadraticForm_error (G : Mat2) (x : Plane) :
    |quadraticForm G x - ‖x‖^2| ≤ ‖G-(1:Mat2)‖ * ‖x‖^2 := by
  have hrewrite : quadraticForm G x - ‖x‖^2 =
      inner ℝ x (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (G-1) x) := by
    simp [quadraticForm, map_sub, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [hrewrite]
  calc
    |inner ℝ x (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (G-1) x)| ≤
        ‖x‖ * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (G-1) x‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖G-1‖*‖x‖) := mul_le_mul_of_nonneg_left
      ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (G-1)).le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

theorem quadraticForm_bounds (G : Mat2) (e : ℝ) (hG : ‖G-(1:Mat2)‖ ≤ e) (x : Plane) :
    (1-e)*‖x‖^2 ≤ quadraticForm G x ∧ quadraticForm G x ≤ (1+e)*‖x‖^2 := by
  have h := (quadraticForm_error G x).trans
    (mul_le_mul_of_nonneg_right hG (sq_nonneg ‖x‖))
  have hh := abs_le.mp h
  constructor <;> nlinarith

theorem quadraticForm_metric_pow (A : Mat2) (t : ℝ) (hdet : A.det=1)
    (n : ℕ) (x : Plane) :
    quadraticForm (metricMatrix A t)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A^n) x) =
      quadraticForm (metricMatrix A t) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := fun y => (quadraticForm_conjugate (metricMatrix A t) A y).trans
      (congrArg (fun G => quadraticForm G y) (metricMatrix_preserved A t hdet))
    rw [pow_succ', map_mul, mul_apply_eq_comp, h, ih]

/-- Quantitative operator bound from a genuinely preserved positive metric. -/
theorem norm_le_of_preserved_metric (G A : Mat2) (e : ℝ)
    (hG : ‖G-(1:Mat2)‖ ≤ e) (he : e<1)
    (hinv : ∀ x : Plane,
      quadraticForm G (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A x)=quadraticForm G x) :
    ‖A‖ ≤ Real.sqrt ((1+e)/(1-e)) := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans hG
  have hden : 0<1-e := by linarith
  have hr : 0 ≤ (1+e)/(1-e) := by positivity
  let c := Real.sqrt ((1+e)/(1-e))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hceq : (1-e)*c^2=1+e := by
    dsimp [c]
    rw [Real.sq_sqrt hr]
    field_simp
  change ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A‖ ≤ c
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have hlow := (quadraticForm_bounds G e hG
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A x)).1
  have hupp := (quadraticForm_bounds G e hG x).2
  rw [hinv] at hlow
  have hq : (1-e)*(c*‖x‖)^2=(1+e)*‖x‖^2 := by
    rw [mul_pow, ← mul_assoc, hceq]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  apply (mul_le_mul_iff_right₀ hden).mp
  rw [hq]
  exact hlow.trans hupp

/-- Lemma 3.1, pointwise in every integer power (equivalent to its supremum bound). -/
theorem near_rotation_power_bound (A : Mat2) (t e : ℝ) (hdet : A.det=1)
    (hs : Real.sin t ≠ 0) (hclose : ‖A-ACInstability.rotation t‖ ≤ e)
    (hsmall : 2*e/|Real.sin t|<1) (r : ℤ) :
    ‖A^r‖ ≤ Real.sqrt ((1+2*e/|Real.sin t|)/(1-2*e/|Real.sin t|)) := by
  have hnat : ∀ n : ℕ, ‖A^n‖ ≤
      Real.sqrt ((1+2*e/|Real.sin t|)/(1-2*e/|Real.sin t|)) := by
    intro n
    exact norm_le_of_preserved_metric (metricMatrix A t) (A^n) (2*e/|Real.sin t|)
      (metricMatrix_close A t e hs hclose) hsmall (quadraticForm_metric_pow A t hdet n)
  cases r with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat n
  | negSucc n =>
    have hdn : (A^(n+1)).det=1 := by rw [Matrix.det_pow, hdet, one_pow]
    rw [zpow_negSucc, norm_inverse_of_det_one _ hdn]
    exact hnat (n+1)
end ACInstability.Transfer

