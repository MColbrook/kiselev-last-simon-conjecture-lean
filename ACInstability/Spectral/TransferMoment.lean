module
public import ACInstability.Spectral.MomentMeasure
public import Mathlib.Tactic.Positivity

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped BoundedContinuousFunction Matrix Matrix.Norms.L2Operator
namespace ACInstability.Spectral

theorem matrix_opNorm_sq_le_entries (A : Transfer.Mat2) :
    ‖A‖^2 ≤ (A 0 0)^2+(A 0 1)^2+(A 1 0)^2+(A 1 1)^2 := by
  let S := (A 0 0)^2+(A 0 1)^2+(A 1 0)^2+(A 1 1)^2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A
  have hnorm (x : Transfer.Plane) : ‖x‖^2=(x 0)^2+(x 1)^2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hT (x : Transfer.Plane) :
      ‖T x‖^2=(A 0 0*x 0+A 0 1*x 1)^2+(A 1 0*x 0+A 1 1*x 1)^2 := by
    rw [hnorm]
    simp [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hop : ‖T‖ ≤ Real.sqrt S := by
    apply T.opNorm_le_bound (Real.sqrt_nonneg S)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [hT, mul_pow, Real.sq_sqrt hS, hnorm]
    dsimp [S]
    nlinarith [sq_nonneg (A 0 0*x 1-A 0 1*x 0),
      sq_nonneg (A 1 0*x 1-A 1 1*x 0)]
  have hsquare := (sq_le_sq₀ (norm_nonneg T) (Real.sqrt_nonneg S)).mpr hop
  rw [Real.sq_sqrt hS] at hsquare
  exact hsquare

/-- Exact polynomial entries of the genuine transfer product after at least
two sites. The second column is the negative tail Dirichlet solution. -/
theorem discreteTransfer_polynomial_entries (v : ℕ →ᵇ ℝ) (E : ℝ) (n : ℕ) :
    Transfer.discreteTransfer v E (n+2) =
      !![dirichletSymbol v (n+2) E, -dirichletSymbol (tailPotential v) (n+1) E;
        dirichletSymbol v (n+1) E, -dirichletSymbol (tailPotential v) n E] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Transfer.discreteTransfer, Transfer.discreteTransferFrom,
        ACInstability.discreteFree, dirichletSymbol, tailPotential_apply,
        Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  | succ n ih =>
    have hstep : Transfer.discreteTransfer v E (n+1+2) =
        ACInstability.discreteFree (E-v (n+2))*Transfer.discreteTransfer v E (n+2) := by
      simp only [Transfer.discreteTransfer, Transfer.discreteTransferFrom,
        Nat.zero_add, Nat.add_assoc]
    rw [hstep, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ACInstability.discreteFree, dirichletSymbol, tailPotential_apply,
        Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem discreteTransfer_continuous (v : ℕ →ᵇ ℝ) (n : ℕ) :
    Continuous (fun E : ℝ => Transfer.discreteTransfer v E n) := by
  induction n with
  | zero => change Continuous (fun _ : ℝ => (1 : Transfer.Mat2)); exact continuous_const
  | succ n ih =>
    have heq (E : ℝ) : Transfer.discreteTransfer v E (n+1)=
        ACInstability.discreteFree (E-v n)*Transfer.discreteTransfer v E n := by
      simp only [Transfer.discreteTransfer, Transfer.discreteTransferFrom, Nat.zero_add]
    simp only [heq]
    apply Continuous.mul _ ih
    unfold ACInstability.discreteFree
    fun_prop

@[expose] def transferSquareMajorant (v : ℕ →ᵇ ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, E => (dirichletSymbol v 1 E)^2+2
  | n+2, E => (dirichletSymbol v (n+2) E)^2+
      (dirichletSymbol (tailPotential v) (n+1) E)^2+
      (dirichletSymbol v (n+1) E)^2+(dirichletSymbol (tailPotential v) n E)^2

theorem discreteTransfer_sq_le_majorant (v : ℕ →ᵇ ℝ) (n : ℕ) (E : ℝ) :
    ‖Transfer.discreteTransfer v E n‖^2 ≤ transferSquareMajorant v n E := by
  cases n with
  | zero => simp [Transfer.discreteTransfer, Transfer.discreteTransferFrom, transferSquareMajorant]
  | succ n =>
    cases n with
    | zero =>
      have h := matrix_opNorm_sq_le_entries (ACInstability.discreteFree (E-v 0))
      convert h using 1 <;>
        simp [Transfer.discreteTransfer, Transfer.discreteTransferFrom,
          ACInstability.discreteFree, dirichletSymbol, transferSquareMajorant] <;> ring
    | succ n =>
      have h := matrix_opNorm_sq_le_entries (Transfer.discreteTransfer v E (n+2))
      change ‖Transfer.discreteTransfer v E (n+2)‖^2 ≤ transferSquareMajorant v (n+2) E
      rw [discreteTransfer_polynomial_entries]
      rw [discreteTransfer_polynomial_entries] at h
      simpa [transferSquareMajorant] using h

theorem transferSquareMajorant_integrable (v : ℕ →ᵇ ℝ) (n : ℕ) :
    Integrable (transferSquareMajorant v n) (commonACMeasure v) := by
  cases n with
  | zero => exact integrable_const 1
  | succ n =>
    cases n with
    | zero => exact (commonACMeasure_dirichlet_integrable v 1).add (integrable_const 2)
    | succ n =>
      exact (((commonACMeasure_dirichlet_integrable v (n+2)).add
          (commonACMeasure_tail_integrable v (n+1))).add
          (commonACMeasure_dirichlet_integrable v (n+1))).add
          (commonACMeasure_tail_integrable v n)

theorem transferSquareMajorant_integral_le (v : ℕ →ᵇ ℝ) (n : ℕ) :
    ∫ E : ℝ, transferSquareMajorant v n E ∂commonACMeasure v ≤ 4 := by
  cases n with
  | zero =>
    change (∫ _ : ℝ, (1 : ℝ) ∂commonACMeasure v) ≤ 4
    simp only [integral_const, smul_eq_mul, mul_one]
    linarith [commonACMeasure_mass_le_one v]
  | succ n =>
    cases n with
    | zero =>
      change (∫ E : ℝ, (dirichletSymbol v 1 E)^2+2 ∂commonACMeasure v) ≤ 4
      rw [integral_add (commonACMeasure_dirichlet_integrable v 1) (integrable_const 2),
        integral_const]
      simp only [smul_eq_mul]
      linarith [commonACMeasure_dirichlet_moment v 1, commonACMeasure_mass_le_one v]
    | succ n =>
      change (∫ E : ℝ, (dirichletSymbol v (n+2) E)^2+
        (dirichletSymbol (tailPotential v) (n+1) E)^2+
        (dirichletSymbol v (n+1) E)^2+(dirichletSymbol (tailPotential v) n E)^2
          ∂commonACMeasure v) ≤ 4
      have hAB : Integrable (fun E : ℝ => (dirichletSymbol v (n+2) E)^2+
          (dirichletSymbol (tailPotential v) (n+1) E)^2) (commonACMeasure v) :=
        (commonACMeasure_dirichlet_integrable v (n+2)).add (commonACMeasure_tail_integrable v (n+1))
      have hABC : Integrable (fun E : ℝ => (dirichletSymbol v (n+2) E)^2+
          (dirichletSymbol (tailPotential v) (n+1) E)^2+
          (dirichletSymbol v (n+1) E)^2) (commonACMeasure v) :=
        hAB.add (commonACMeasure_dirichlet_integrable v (n+1))
      rw [integral_add hABC (commonACMeasure_tail_integrable v n),
        integral_add hAB (commonACMeasure_dirichlet_integrable v (n+1)),
        integral_add (commonACMeasure_dirichlet_integrable v (n+2))
        (commonACMeasure_tail_integrable v (n+1))]
      linarith [commonACMeasure_dirichlet_moment v (n+2), commonACMeasure_tail_moment v (n+1),
        commonACMeasure_dirichlet_moment v (n+1), commonACMeasure_tail_moment v n]

theorem commonACMeasure_transfer_integrable (v : ℕ →ᵇ ℝ) (n : ℕ) :
    Integrable (fun E : ℝ => ‖Transfer.discreteTransfer v E n‖^2) (commonACMeasure v) := by
  apply (transferSquareMajorant_integrable v n).mono'
    ((discreteTransfer_continuous v n).norm.pow 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun E => by
    change ‖‖Transfer.discreteTransfer v E n‖^2‖ ≤ transferSquareMajorant v n E
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact discreteTransfer_sq_le_majorant v n E

/-- A uniform squared-transfer moment for the actual common AC measure.
This establishes the spectral input of the endpoint argument with constant 4. -/
theorem commonACMeasure_transfer_moment (v : ℕ →ᵇ ℝ) (n : ℕ) :
    ∫ E : ℝ, ‖Transfer.discreteTransfer v E n‖^2 ∂commonACMeasure v ≤ 4 := by
  exact (integral_mono (commonACMeasure_transfer_integrable v n)
    (transferSquareMajorant_integrable v n) (discreteTransfer_sq_le_majorant v n)).trans
      (transferSquareMajorant_integral_le v n)

end ACInstability.Spectral
