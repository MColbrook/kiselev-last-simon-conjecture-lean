module
public import ACInstability.Transfers.Recurrence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.NormNum

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
namespace ACInstability.Transfer

@[expose] def positiveColumn (v : ℕ → ℝ) (E : ℝ) (a : ℕ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => ((E-v (a+n))*(positiveColumn v E a n).1-(positiveColumn v E a n).2,
      (positiveColumn v E a n).1)

theorem positiveColumn_cone (v : ℕ → ℝ) (E δ : ℝ) (a : ℕ) (hδ : 0<δ)
    (hv : ∀ n, 2+δ≤E-v (a+n)) (n : ℕ) :
    0≤(positiveColumn v E a n).2 ∧
      (positiveColumn v E a n).2≤(positiveColumn v E a n).1 ∧
      (1+δ)^n≤(positiveColumn v E a n).1 := by
  induction n with
  | zero => simp [positiveColumn]
  | succ n ih =>
    have hx : 0≤(positiveColumn v E a n).1 := ih.1.trans ih.2.1
    have hg : (1+δ)*(positiveColumn v E a n).1 ≤
        (E-v (a+n))*(positiveColumn v E a n).1-(positiveColumn v E a n).2 := by
      have hh := mul_le_mul_of_nonneg_right (hv n) hx
      nlinarith [ih.2.1]
    simp only [positiveColumn, pow_succ]
    refine ⟨hx,?_,?_⟩
    · nlinarith
    · exact (mul_le_mul_of_nonneg_right ih.2.2 (by linarith)).trans (by nlinarith [hg])

theorem discreteTransferFrom_first_column (v : ℕ → ℝ) (E : ℝ) (a n : ℕ) :
    (discreteTransferFrom v E a n) 0 0=(positiveColumn v E a n).1 ∧
      (discreteTransferFrom v E a n) 1 0=(positiveColumn v E a n).2 := by
  induction n with
  | zero => simp [discreteTransferFrom,positiveColumn]
  | succ n ih =>
    simp [discreteTransferFrom,positiveColumn,ACInstability.discreteFree,
      Matrix.mul_apply,Fin.sum_univ_two,ih.1,ih.2]
    ring

/-- Uniform hyperbolicity outside the free band, proved directly from the
actual recurrence on a fixed spatial tail. -/
theorem discreteTransferFrom_growth_above (v : ℕ → ℝ) (E δ : ℝ) (a : ℕ) (hδ : 0<δ)
    (hv : ∀ n, 2+δ≤E-v (a+n)) (n : ℕ) :
    (1+δ)^n≤‖discreteTransferFrom v E a n‖ := by
  have hc := (positiveColumn_cone v E δ a hδ hv n).2.2
  have he := (discreteTransferFrom_first_column v E a n).1
  exact hc.trans (he ▸ (le_abs_self _).trans (abs_entry_le_norm _ 0 0))

@[expose] def coordinateFlip : Mat2 := !![1,0;0,-1]
@[expose] def flipConjugate (A : Mat2) : Mat2 := !![A 0 0,-A 0 1;-A 1 0,A 1 1]

theorem coordinateFlip_unitary : coordinateFlip∈unitary Mat2 := by
  apply Unitary.mem_iff.mpr
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [coordinateFlip,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply]

theorem flipConjugate_eq (A : Mat2) : flipConjugate A=coordinateFlip*A*coordinateFlip := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipConjugate,coordinateFlip,Matrix.mul_apply,
    Matrix.vecMul,dotProduct,Fin.sum_univ_two]

theorem norm_flipConjugate (A : Mat2) : ‖flipConjugate A‖=‖A‖ := by
  rw [flipConjugate_eq, CStarRing.norm_mul_mem_unitary _ coordinateFlip_unitary,
    CStarRing.norm_mem_unitary_mul _ coordinateFlip_unitary]

theorem discreteTransferFrom_neg (v : ℕ → ℝ) (E : ℝ) (a n : ℕ) :
    discreteTransferFrom (fun k => -v k) (-E) a n =
      (-1:ℝ)^n • flipConjugate (discreteTransferFrom v E a n) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [discreteTransferFrom,flipConjugate]
  | succ n ih =>
    rw [discreteTransferFrom,ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [discreteTransferFrom,flipConjugate,ACInstability.discreteFree,
        Matrix.mul_apply,Fin.sum_univ_two,pow_succ] <;> ring

theorem discreteTransferFrom_neg_norm (v : ℕ → ℝ) (E : ℝ) (a n : ℕ) :
    ‖discreteTransferFrom (fun k => -v k) (-E) a n‖=‖discreteTransferFrom v E a n‖ := by
  rw [discreteTransferFrom_neg,norm_smul,norm_pow,norm_flipConjugate]
  simp

theorem discreteTransferFrom_growth_below (v : ℕ → ℝ) (E δ : ℝ) (a : ℕ) (hδ : 0<δ)
    (hv : ∀ n, E-v (a+n)≤-2-δ) (n : ℕ) :
    (1+δ)^n≤‖discreteTransferFrom v E a n‖ := by
  rw [← discreteTransferFrom_neg_norm]
  apply discreteTransferFrom_growth_above _ _ δ a hδ
  intro n
  linarith [hv n]
end ACInstability.Transfer
