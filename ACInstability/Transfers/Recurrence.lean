module
public import ACInstability.Transfers.Euclidean
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring

/-! Fundamental matrices for the actual half-line Jacobi recurrence, with
zero-based potential coordinates (source site n+1) and energy-independent
spatial endpoints. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
namespace ACInstability.Transfer

/-- Transfer across `len` sites beginning at zero-based potential site `a`.
Matrix multiplication is ordered so column states propagate to the right. -/
@[expose] def discreteTransferFrom (v : ℕ → ℝ) (E : ℝ) (a : ℕ) : ℕ → Mat2
  | 0 => 1
  | n+1 => ACInstability.discreteFree (E-v (a+n))*discreteTransferFrom v E a n

/-- Transfer from the left endpoint across the first n sites. -/
@[expose] def discreteTransfer (v : ℕ → ℝ) (E : ℝ) (n : ℕ) : Mat2 :=
  discreteTransferFrom v E 0 n

theorem discreteTransferFrom_det (v : ℕ → ℝ) (E : ℝ) (a n : ℕ) :
    (discreteTransferFrom v E a n).det=1 := by
  induction n with
  | zero => simp [discreteTransferFrom]
  | succ n ih => simp [discreteTransferFrom, Matrix.det_mul, ACInstability.discreteFree_det, ih]

theorem discreteTransfer_det (v : ℕ → ℝ) (E : ℝ) (n : ℕ) :
    (discreteTransfer v E n).det=1 := discreteTransferFrom_det v E 0 n

theorem discreteTransferFrom_concat (v : ℕ → ℝ) (E : ℝ) (a n m : ℕ) :
    discreteTransferFrom v E a (n+m) =
      discreteTransferFrom v E (a+n) m * discreteTransferFrom v E a n := by
  induction m with
  | zero => simp [discreteTransferFrom]
  | succ m ih =>
    change ACInstability.discreteFree (E-v (a+(n+m))) *
        discreteTransferFrom v E a (n+m) =
      (ACInstability.discreteFree (E-v ((a+n)+m)) *
        discreteTransferFrom v E (a+n) m) * discreteTransferFrom v E a n
    rw [Nat.add_assoc, mul_assoc]
    exact congrArg (fun M => ACInstability.discreteFree (E-v (a+(n+m))) * M) ih

theorem discreteTransfer_concat (v : ℕ → ℝ) (E : ℝ) (a n : ℕ) :
    discreteTransfer v E (a+n) =
      discreteTransferFrom v E a n * discreteTransfer v E a := by
  simpa only [discreteTransfer, Nat.zero_add] using discreteTransferFrom_concat v E 0 a n

/-- The genuine interval transfer equals the relative fundamental matrix. -/
theorem discreteTransfer_relative (v : ℕ → ℝ) (E : ℝ) (a n : ℕ) :
    discreteTransfer v E (a+n) * (discreteTransfer v E a)⁻¹ =
      discreteTransferFrom v E a n := by
  have hu : IsUnit (discreteTransfer v E a).det := by rw [discreteTransfer_det]; exact isUnit_one
  rw [discreteTransfer_concat, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]

/-- The exact norm product used by the endpoint measure theorem. -/
theorem discreteTransfer_relative_norm_le (v : ℕ → ℝ) (E : ℝ) (a n : ℕ) :
    ‖discreteTransferFrom v E a n‖ ≤
      ‖discreteTransfer v E (a+n)‖ * ‖discreteTransfer v E a‖ := by
  rw [← discreteTransfer_relative]
  exact (norm_mul_le _ _).trans_eq
    (congrArg (fun z => ‖discreteTransfer v E (a+n)‖*z)
      (norm_inverse_of_det_one _ (discreteTransfer_det v E a)))

/-- `(u_ (n+1),u_n)` is the column state at integer position n. -/
@[expose] def sequenceState (u : ℕ → ℝ) (n : ℕ) : Fin 2 → ℝ := ![u (n+1),u n]

theorem discreteFree_propagates_state (v : ℕ → ℝ) (E : ℝ) (u : ℕ → ℝ) (n : ℕ)
    (h : u (n+2)=(E-v n)*u (n+1)-u n) :
    ACInstability.discreteFree (E-v n) *ᵥ sequenceState u n = sequenceState u (n+1) := by
  ext i
  fin_cases i <;> simp [ACInstability.discreteFree, sequenceState, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, h]
  all_goals ring

/-- Fundamental matrices solve the recurrence with the specified initial data. -/
theorem discreteTransfer_propagates_state (v : ℕ → ℝ) (E : ℝ) (u : ℕ → ℝ)
    (h : ∀ n, u (n+2)=(E-v n)*u (n+1)-u n) (n : ℕ) :
    discreteTransfer v E n *ᵥ sequenceState u 0 = sequenceState u n := by
  induction n with
  | zero => simp [discreteTransfer, discreteTransferFrom]
  | succ n ih =>
    simp only [discreteTransfer, discreteTransferFrom, Nat.zero_add] at ih ⊢
    rw [← Matrix.mulVec_mulVec, ih, discreteFree_propagates_state v E u n (h n)]

/-- Only the values on the transferred finite interval affect the matrix. -/
theorem discreteTransferFrom_congr (v w : ℕ → ℝ) (E : ℝ) (a n : ℕ)
    (h : ∀ i, i<n → v (a+i)=w (a+i)) :
    discreteTransferFrom v E a n = discreteTransferFrom w E a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [discreteTransferFrom]
    rw [h n (by omega), ih (by intro i hi; exact h i (by omega))]

/-- A constant added potential is exactly an energy shift. -/
theorem discreteTransferFrom_energy_shift (v : ℕ → ℝ) (E c : ℝ) (a n : ℕ) :
    discreteTransferFrom (fun k=>v k+c) E a n = discreteTransferFrom v (E-c) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [discreteTransferFrom, ih]
    congr 2
    ring
end ACInstability.Transfer



