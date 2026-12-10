module

public import ACInstability.Transfers.Recurrence
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic.NoncommRing

/-! Complex-energy transfer stability used to prove the absolutely continuous
spectral conclusion directly. The auxiliary complex matrices use Mathlib's
row-sum operator norm on the sup-normed complex plane. The hypotheses below
use the actual Euclidean norm of the real transfer matrices, with a proved
factor-two comparison. This auxiliary choice does not redefine the real
Euclidean transfer norms in the paper or its conclusions. -/

public section
noncomputable section

open scoped Matrix Matrix.Norms.Operator
open ACInstability.Transfer

namespace ACInstability.Spectral

abbrev ComplexMat2 := Matrix (Fin 2) (Fin 2) ℂ

@[expose] def complexStep (z : ℂ) (a : ℝ) : ComplexMat2 := !![z - (a : ℂ), -1; 1, 0]

@[expose] def complexTransfer (v : ℕ → ℝ) (z : ℂ) : ℕ → ComplexMat2
  | 0 => 1
  | n + 1 => complexStep z (v n) * complexTransfer v z n

@[expose] def embedRealMatrix (A : Mat2) : ComplexMat2 := A.map Complex.ofRealHom

theorem embedRealMatrix_mul (A B : Mat2) :
    embedRealMatrix (A * B) = embedRealMatrix A * embedRealMatrix B := Matrix.map_mul

theorem embedRealMatrix_one : embedRealMatrix (1 : Mat2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedRealMatrix]

theorem embedRealMatrix_step (E a : ℝ) :
    embedRealMatrix (ACInstability.discreteFree (E - a)) = complexStep (E : ℂ) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedRealMatrix, ACInstability.discreteFree, complexStep]

theorem complexStep_det (z : ℂ) (a : ℝ) : (complexStep z a).det = 1 := by
  simp [complexStep, Matrix.det_fin_two_of]

theorem complexTransfer_det (v : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    (complexTransfer v z n).det = 1 := by
  induction n with
  | zero => simp [complexTransfer]
  | succ n ih => simp only [complexTransfer, Matrix.det_mul, complexStep_det, ih, one_mul]

theorem complexTransfer_real (v : ℕ → ℝ) (E : ℝ) (n : ℕ) :
    complexTransfer v (E : ℂ) n = embedRealMatrix (discreteTransfer v E n) := by
  induction n with
  | zero => simpa only [complexTransfer, discreteTransfer, discreteTransferFrom] using embedRealMatrix_one.symm
  | succ n ih =>
    simp only [complexTransfer, discreteTransfer, discreteTransferFrom, Nat.zero_add] at ih ⊢
    rw [embedRealMatrix_mul, embedRealMatrix_step, ih]

theorem complexTransfer_real_inverse (v : ℕ → ℝ) (E : ℝ) (n : ℕ) :
    (complexTransfer v (E : ℂ) n)⁻¹ = embedRealMatrix ((discreteTransfer v E n)⁻¹) := by
  rw [complexTransfer_real]
  apply Matrix.inv_eq_left_inv
  rw [← embedRealMatrix_mul,
    Matrix.nonsing_inv_mul _ (by rw [discreteTransfer_det]; exact isUnit_one), embedRealMatrix_one]

theorem complex_matrix_norm_fin_two (A : ComplexMat2) :
    ‖A‖ = max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) := by
  rw [Matrix.linfty_opNorm_def]
  simp [Finset.univ_fin2]

theorem complex_entry_norm_le (A : ComplexMat2) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  rw [complex_matrix_norm_fin_two]
  have hleft := le_max_left (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖)
  have hright := le_max_right (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖)
  fin_cases i <;> fin_cases j
  · change ‖A 0 0‖ ≤ _
    nlinarith [norm_nonneg (A 0 1)]
  · change ‖A 0 1‖ ≤ _
    nlinarith [norm_nonneg (A 0 0)]
  · change ‖A 1 0‖ ≤ _
    nlinarith [norm_nonneg (A 1 1)]
  · change ‖A 1 1‖ ≤ _
    nlinarith [norm_nonneg (A 1 0)]

theorem complex_matrix_norm_le_two_of_entries (A : ComplexMat2) (C : ℝ)
    (h : ∀ i j, ‖A i j‖ ≤ C) : ‖A‖ ≤ 2 * C := by
  rw [complex_matrix_norm_fin_two]
  exact max_le (by linarith [h 0 0, h 0 1]) (by linarith [h 1 0, h 1 1])

/-- The auxiliary complex row-sum norm is controlled by twice the genuine
real Euclidean operator norm. -/
theorem embedRealMatrix_norm_le (A : Mat2) :
    ‖embedRealMatrix A‖ ≤ 2 * euclideanOpNorm A := by
  apply complex_matrix_norm_le_two_of_entries
  intro i j
  change ‖((A i j : ℝ) : ℂ)‖ ≤ euclideanOpNorm A
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact ACInstability.Transfer.abs_entry_le_norm A i j

theorem complex_inverse_norm_le (A : ComplexMat2) (hdet : A.det = 1) : ‖A⁻¹‖ ≤ 2 * ‖A‖ := by
  rw [Matrix.inv_def, hdet]
  simp only [Ring.inverse_one, one_smul]
  apply complex_matrix_norm_le_two_of_entries
  intro i j
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · change ‖A 1 1‖ ≤ ‖A‖
    exact complex_entry_norm_le A _ _
  · change ‖-A 0 1‖ ≤ ‖A‖
    rw [norm_neg]
    exact complex_entry_norm_le A _ _
  · change ‖-A 1 0‖ ≤ ‖A‖
    rw [norm_neg]
    exact complex_entry_norm_le A _ _
  · change ‖A 0 0‖ ≤ ‖A‖
    exact complex_entry_norm_le A _ _

theorem complexTransfer_reference_norm_le (v : ℕ → ℝ) (E C : ℝ)
    (hbound : ∀ n : ℕ, euclideanOpNorm (discreteTransfer v E n) ≤ C) (n : ℕ) :
    ‖complexTransfer v (E : ℂ) n‖ ≤ 2 * C := by
  rw [complexTransfer_real]
  exact (embedRealMatrix_norm_le _).trans (mul_le_mul_of_nonneg_left (hbound n) (by norm_num))

theorem complexTransfer_reference_inverse_norm_le (v : ℕ → ℝ) (E C : ℝ)
    (hbound : ∀ n : ℕ, euclideanOpNorm (discreteTransfer v E n) ≤ C) (n : ℕ) :
    ‖(complexTransfer v (E : ℂ) n)⁻¹‖ ≤ 2 * C := by
  rw [complexTransfer_real_inverse]
  apply (embedRealMatrix_norm_le _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hinv : euclideanOpNorm ((discreteTransfer v E n)⁻¹) = euclideanOpNorm (discreteTransfer v E n) :=
    ACInstability.Transfer.norm_inverse_of_det_one _ (discreteTransfer_det v E n)
  rw [hinv]
  exact hbound n

theorem complexStep_difference_norm (z w : ℂ) (a : ℝ) :
    ‖complexStep z a - complexStep w a‖ = ‖z - w‖ := by
  rw [complex_matrix_norm_fin_two]
  simp [complexStep, sub_sub_sub_cancel_right]

theorem complexTransfer_inverse_mul (v : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    (complexTransfer v z n)⁻¹ * complexTransfer v z n = 1 :=
  Matrix.nonsing_inv_mul _ (by rw [complexTransfer_det]; exact isUnit_one)

theorem complexTransfer_mul_inverse (v : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    complexTransfer v z n * (complexTransfer v z n)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [complexTransfer_det]; exact isUnit_one)

theorem reference_inverse_step (v : ℕ → ℝ) (E : ℝ) (n : ℕ) :
    (complexTransfer v (E : ℂ) (n + 1))⁻¹ * complexStep (E : ℂ) (v n) =
      (complexTransfer v (E : ℂ) n)⁻¹ := by
  calc
    _ = ((complexTransfer v (E : ℂ) (n + 1))⁻¹ * complexStep (E : ℂ) (v n)) *
        (complexTransfer v (E : ℂ) n * (complexTransfer v (E : ℂ) n)⁻¹) := by
      rw [complexTransfer_mul_inverse, mul_one]
    _ = ((complexTransfer v (E : ℂ) (n + 1))⁻¹ *
        (complexStep (E : ℂ) (v n) * complexTransfer v (E : ℂ) n)) *
        (complexTransfer v (E : ℂ) n)⁻¹ := by simp only [mul_assoc]
    _ = _ := by
      change ((complexTransfer v (E : ℂ) (n + 1))⁻¹ * complexTransfer v (E : ℂ) (n + 1)) * _ = _
      rw [complexTransfer_inverse_mul, one_mul]

/-- The interaction matrix relative to the real-energy fundamental matrix. -/
@[expose] def transferInteraction (v : ℕ → ℝ) (E : ℝ) (z : ℂ) (n : ℕ) : ComplexMat2 :=
  (complexTransfer v (E : ℂ) n)⁻¹ * complexTransfer v z n

@[expose] def transferIncrement (v : ℕ → ℝ) (E : ℝ) (z : ℂ) (n : ℕ) : ComplexMat2 :=
  1 + (complexTransfer v (E : ℂ) (n + 1))⁻¹ *
    (complexStep z (v n) - complexStep (E : ℂ) (v n)) * complexTransfer v (E : ℂ) n

/-- Exact discrete variation of constants, before taking any norm bounds. -/
theorem transferInteraction_succ (v : ℕ → ℝ) (E : ℝ) (z : ℂ) (n : ℕ) :
    transferInteraction v E z (n + 1) = transferIncrement v E z n * transferInteraction v E z n := by
  unfold transferInteraction transferIncrement
  symm
  calc
    _ = (complexTransfer v (E : ℂ) n)⁻¹ * complexTransfer v z n +
        (complexTransfer v (E : ℂ) (n + 1))⁻¹ *
          (complexStep z (v n) - complexStep (E : ℂ) (v n)) *
          (complexTransfer v (E : ℂ) n * (complexTransfer v (E : ℂ) n)⁻¹) *
          complexTransfer v z n := by noncomm_ring
    _ = (complexTransfer v (E : ℂ) n)⁻¹ * complexTransfer v z n +
        (complexTransfer v (E : ℂ) (n + 1))⁻¹ *
          (complexStep z (v n) - complexStep (E : ℂ) (v n)) * complexTransfer v z n := by
      rw [complexTransfer_mul_inverse, mul_one]
    _ = ((complexTransfer v (E : ℂ) (n + 1))⁻¹ * complexStep (E : ℂ) (v n) +
        (complexTransfer v (E : ℂ) (n + 1))⁻¹ *
          (complexStep z (v n) - complexStep (E : ℂ) (v n))) * complexTransfer v z n := by
      rw [reference_inverse_step]
      noncomm_ring
    _ = (complexTransfer v (E : ℂ) (n + 1))⁻¹ *
        (complexStep z (v n) * complexTransfer v z n) := by noncomm_ring
    _ = _ := rfl

theorem transferIncrement_norm_le (v : ℕ → ℝ) (E C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, euclideanOpNorm (discreteTransfer v E n) ≤ C) (z : ℂ) (n : ℕ) :
    ‖transferIncrement v E z n‖ ≤ 1 + 4 * C ^ 2 * ‖z - (E : ℂ)‖ := by
  unfold transferIncrement
  calc
    _ ≤ 1 + ‖(complexTransfer v (E : ℂ) (n + 1))⁻¹ *
        (complexStep z (v n) - complexStep (E : ℂ) (v n)) * complexTransfer v (E : ℂ) n‖ := by
      simpa only [norm_one] using norm_add_le (1 : ComplexMat2) _
    _ ≤ 1 + (‖(complexTransfer v (E : ℂ) (n + 1))⁻¹‖ *
        ‖complexStep z (v n) - complexStep (E : ℂ) (v n)‖) * ‖complexTransfer v (E : ℂ) n‖ := by
      apply add_le_add le_rfl
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 + ((2 * C) * ‖z - (E : ℂ)‖) * (2 * C) := by
      rw [complexStep_difference_norm]
      apply add_le_add le_rfl
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right
          (complexTransfer_reference_inverse_norm_le v E C hbound (n + 1)) (norm_nonneg _)
      · exact complexTransfer_reference_norm_le v E C hbound n
      · exact norm_nonneg _
      · positivity
    _ = _ := by ring

theorem transferInteraction_norm_le_pow (v : ℕ → ℝ) (E C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, euclideanOpNorm (discreteTransfer v E n) ≤ C) (z : ℂ) (n : ℕ) :
    ‖transferInteraction v E z n‖ ≤ (1 + 4 * C ^ 2 * ‖z - (E : ℂ)‖) ^ n := by
  induction n with
  | zero => simp [transferInteraction, complexTransfer]
  | succ n ih =>
    rw [transferInteraction_succ, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (transferIncrement_norm_le v E C hC hbound z n)
      ih (norm_nonneg _) (by positivity))

theorem complexTransfer_eq_reference_mul_interaction (v : ℕ → ℝ) (E : ℝ) (z : ℂ) (n : ℕ) :
    complexTransfer v z n = complexTransfer v (E : ℂ) n * transferInteraction v E z n := by
  rw [transferInteraction, ← mul_assoc, complexTransfer_mul_inverse, one_mul]

/-- Quantitative complex-energy stability of the actual recurrence under a
uniform bound on its real Euclidean fundamental matrices. -/
theorem complexTransfer_norm_le_exp (v : ℕ → ℝ) (E C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, euclideanOpNorm (discreteTransfer v E n) ≤ C) (z : ℂ) (n : ℕ) :
    ‖complexTransfer v z n‖ ≤ 2 * C * Real.exp (4 * C ^ 2 * ‖z - (E : ℂ)‖ * (n : ℝ)) := by
  have hpow : (1 + 4 * C ^ 2 * ‖z - (E : ℂ)‖) ^ n ≤
      Real.exp (4 * C ^ 2 * ‖z - (E : ℂ)‖ * (n : ℝ)) := by
    calc
      _ ≤ (Real.exp (4 * C ^ 2 * ‖z - (E : ℂ)‖)) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        simpa only [add_comm] using Real.add_one_le_exp (4 * C ^ 2 * ‖z - (E : ℂ)‖)
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [complexTransfer_eq_reference_mul_interaction v E z n]
  exact (norm_mul_le _ _).trans (mul_le_mul (complexTransfer_reference_norm_le v E C hbound n)
    ((transferInteraction_norm_le_pow v E C hC hbound z n).trans hpow) (norm_nonneg _) (by positivity))

/-- The inverse fundamental matrix remains uniformly bounded throughout the
complex-energy scale `n * |z-E| ≤ 1`. -/
theorem complexTransfer_inverse_uniform_bound (v : ℕ → ℝ) (E C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, euclideanOpNorm (discreteTransfer v E n) ≤ C)
    (z : ℂ) (n : ℕ) (hscale : ‖z - (E : ℂ)‖ * (n : ℝ) ≤ 1) :
    ‖(complexTransfer v z n)⁻¹‖ ≤ 4 * C * Real.exp (4 * C ^ 2) := by
  have hexponent : 4 * C ^ 2 * ‖z - (E : ℂ)‖ * (n : ℝ) ≤ 4 * C ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 4 * C ^ 2)]
  calc
    _ ≤ 2 * ‖complexTransfer v z n‖ := complex_inverse_norm_le _ (complexTransfer_det v z n)
    _ ≤ 2 * (2 * C * Real.exp (4 * C ^ 2 * ‖z - (E : ℂ)‖ * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (complexTransfer_norm_le_exp v E C hC hbound z n) (by norm_num)
    _ ≤ 4 * C * Real.exp (4 * C ^ 2) := by
      have h := mul_le_mul_of_nonneg_left (Real.exp_monotone hexponent) (by positivity : 0 ≤ 4 * C)
      nlinarith

end ACInstability.Spectral
