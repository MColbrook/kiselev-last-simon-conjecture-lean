module
public import ACInstability.CellAlgebra
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! The paper's Euclidean operator norm, with its dimension-two inverse identity.
`Matrix.Norms.L2Operator` is used explicitly; no entrywise matrix norm occurs.
The normed matrix/C-star machinery is reused from Mathlib (Hans Parshall and
Mathlib contributors, Apache-2.0). -/

public noncomputable section
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace ACInstability.Transfer

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The Euclidean induced operator norm of a real 2×2 matrix. -/
@[expose] def euclideanOpNorm (A : Mat2) : ℝ := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A‖

/-- Quarter-turn matrix, used as the standard symplectic form. -/
@[expose] def quarterTurn : Mat2 := !![0,-1;1,0]

@[simp] theorem euclideanOpNorm_eq (A : Mat2) : euclideanOpNorm A = ‖A‖ := rfl

theorem quarterTurn_unitary : quarterTurn ∈ unitary Mat2 := by
  apply Unitary.mem_iff.mpr
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [quarterTurn, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply]

/-- Transposition preserves the induced Euclidean norm. -/
theorem norm_transpose (A : Mat2) : ‖A.transpose‖ = ‖A‖ := by
  have h : A.conjTranspose = A.transpose := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [← h]
  exact Matrix.l2_opNorm_conjTranspose A

/-- In dimension two, the adjugate is a pair of orthogonal conjugations of the
transpose; hence its Euclidean operator norm equals that of the matrix. -/
theorem norm_adjugate (A : Mat2) : ‖A.adjugate‖ = ‖A‖ := by
  have hform : A.adjugate = (-quarterTurn) * A.transpose * quarterTurn := by
    rw [Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quarterTurn, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.vecMul, dotProduct]
  rw [hform, CStarRing.norm_mul_mem_unitary _ quarterTurn_unitary,
    neg_mul, norm_neg, CStarRing.norm_mem_unitary_mul _ quarterTurn_unitary,
    norm_transpose]

/-- Equation (2.1), with exactly the paper's Euclidean operator norm. -/
theorem norm_inverse_of_det_one (A : Mat2) (hdet : A.det=1) : ‖A⁻¹‖=‖A‖ := by
  rw [Matrix.inv_def, hdet]
  simpa using norm_adjugate A

/-- A rotation is unitary for the actual Euclidean inner product. -/
theorem rotation_unitary (t : ℝ) : ACInstability.rotation t ∈ unitary Mat2 := by
  have hstar : star (ACInstability.rotation t) = ACInstability.rotation (-t) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ACInstability.rotation, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  apply Unitary.mem_iff.mpr
  rw [hstar, ACInstability.rotation_add, ACInstability.rotation_add]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [ACInstability.rotation]

@[simp] theorem norm_rotation (t : ℝ) : ‖ACInstability.rotation t‖=1 :=
  CStarRing.norm_of_mem_unitary (rotation_unitary t)

theorem norm_rotation_mul (t : ℝ) (A : Mat2) : ‖ACInstability.rotation t * A‖ = ‖A‖ :=
  CStarRing.norm_mem_unitary_mul A (rotation_unitary t)

theorem norm_mul_rotation (A : Mat2) (t : ℝ) : ‖A * ACInstability.rotation t‖ = ‖A‖ :=
  CStarRing.norm_mul_mem_unitary A (rotation_unitary t)

/-- Each matrix entry is bounded by the actual Euclidean operator norm. -/
theorem abs_entry_le_norm (A : Mat2) (i j : Fin 2) : |A i j| ≤ ‖A‖ := by
  let v : Plane := WithLp.toLp 2 (Pi.single j (1:ℝ))
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A
  have hi := PiLp.norm_apply_le (T v) i
  have hv : ‖v‖ = 1 := by simp [v, PiLp.toLp_single]
  have hcoord : T v i = A i j := by
    simp [T, v, Matrix.mulVec_single]
  calc
    |A i j| ≤ ‖T v‖ := by simpa only [hcoord, Real.norm_eq_abs] using hi
    _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
    _ = ‖A‖ := by rw [hv, mul_one]; rfl

/-- Half the absolute trace is bounded by the induced Euclidean norm. -/
theorem half_trace_abs_le_norm (A : Mat2) : |Matrix.trace A / 2| ≤ ‖A‖ := by
  have h0 := abs_entry_le_norm A 0 0
  have h1 := abs_entry_le_norm A 1 1
  rw [Matrix.trace_fin_two, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  calc
    |A 0 0 + A 1 1| ≤ |A 0 0| + |A 1 1| := abs_add_le _ _
    _ ≤ ‖A‖*2 := by linarith
end ACInstability.Transfer



