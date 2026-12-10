module

public import ACInstability.Transfers.Hyperbolic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The literal hyperbolic eigenvalue parameter in the proof of Lemma 3.2.
The inverse-cosh identities reuse Yuval Filmus's Mathlib proofs; the finite
matrix spectrum/characteristic-polynomial equivalence reuses Mathlib's
proofs by Mohanad Ahmed and contributors, all at the pinned revision.
-/

public noncomputable section
open scoped Matrix Matrix.Norms.L2Operator
open Set
namespace ACInstability.Transfer

@[expose] def hyperbolicExponent (A : Mat2) : ℝ :=
  Real.arcosh (|Matrix.trace A / 2|)

@[expose] def hyperbolicSign (A : Mat2) : ℝ :=
  if 0 ≤ Matrix.trace A / 2 then 1 else -1

theorem matrix_spectrum_of_root_pair (A : Mat2) (p m : ℝ)
    (hsum : p + m = Matrix.trace A) (hprod : p * m = A.det) :
    spectrum ℂ (A.map (algebraMap ℝ ℂ)) = {(p : ℂ), (m : ℂ)} := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  simp only [Polynomial.IsRoot, Matrix.charpoly_fin_two]
  have hs : (p : ℂ) + (m : ℂ) = (A.map (algebraMap ℝ ℂ)).trace := by
    simpa [Matrix.trace_fin_two] using congrArg (algebraMap ℝ ℂ) hsum
  have hp : (p : ℂ) * (m : ℂ) = (A.map (algebraMap ℝ ℂ)).det := by
    simpa [Matrix.det_fin_two] using congrArg (algebraMap ℝ ℂ) hprod
  have hfactor :
      z ^ 2 - (A.map (algebraMap ℝ ℂ)).trace * z + (A.map (algebraMap ℝ ℂ)).det =
        (z - (p : ℂ)) * (z - (m : ℂ)) := by
    rw [← hs, ← hp]
    ring
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [hfactor]
  simp [mul_eq_zero, sub_eq_zero]

theorem hyperbolic_parameter (A : Mat2) (hgap : 1 < |Matrix.trace A / 2|) :
    0 < hyperbolicExponent A ∧
    Real.cosh (hyperbolicExponent A) = |Matrix.trace A / 2| ∧
    (Real.sinh (hyperbolicExponent A)) ^ 2 = (Matrix.trace A / 2) ^ 2 - 1 ∧
    Real.exp (hyperbolicExponent A) + Real.exp (-hyperbolicExponent A) =
      2 * |Matrix.trace A / 2| ∧
    Real.exp (hyperbolicExponent A) * Real.exp (-hyperbolicExponent A) = 1 := by
  have hc : Real.cosh (hyperbolicExponent A) = |Matrix.trace A / 2| :=
    Real.cosh_arcosh hgap.le
  refine ⟨Real.arcosh_pos hgap, hc, ?_, ?_, ?_⟩
  · rw [Real.sinh_sq, hc, sq_abs]
  · rw [Real.cosh_eq] at hc
    linarith
  · rw [← Real.exp_add]
    simp

theorem hyperbolic_root_pair (A : Mat2) (hdet : A.det = 1)
    (hgap : 1 < |Matrix.trace A / 2|) :
    (hyperbolicSign A * Real.exp (hyperbolicExponent A) +
      hyperbolicSign A * Real.exp (-hyperbolicExponent A) = Matrix.trace A) ∧
    (hyperbolicSign A * Real.exp (hyperbolicExponent A) *
      (hyperbolicSign A * Real.exp (-hyperbolicExponent A)) = A.det) ∧
    |hyperbolicSign A * Real.exp (hyperbolicExponent A)| = Real.exp (hyperbolicExponent A) ∧
    |hyperbolicSign A * Real.exp (-hyperbolicExponent A)| = Real.exp (-hyperbolicExponent A) := by
  obtain ⟨hg, hc, hsinh, hsum, hprod⟩ := hyperbolic_parameter A hgap
  by_cases ht : 0 ≤ Matrix.trace A / 2
  · simp only [hyperbolicSign, if_pos ht, one_mul]
    rw [abs_of_nonneg ht] at hsum
    exact ⟨by linarith, hprod.trans hdet.symm,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)⟩
  · have hn := le_of_not_ge ht
    simp only [hyperbolicSign, if_neg ht, neg_one_mul, abs_neg,
      abs_of_pos (Real.exp_pos _)]
    rw [abs_of_nonpos hn] at hsum
    exact ⟨by linarith, by simpa only [neg_mul_neg] using hprod.trans hdet.symm,
      by simp, by simp⟩

/-- Both actual eigenvalues, with their signs and reciprocal moduli, and the
exact spectral-radius lower bound for every nonnegative integer power. -/
theorem exact_hyperbolic_spectrum (A : Mat2) (hdet : A.det = 1)
    (hgap : 1 < |Matrix.trace A / 2|) :
    0 < hyperbolicExponent A ∧
    (Real.sinh (hyperbolicExponent A)) ^ 2 = (Matrix.trace A / 2) ^ 2 - 1 ∧
    spectrum ℂ (A.map (algebraMap ℝ ℂ)) =
      {((hyperbolicSign A * Real.exp (hyperbolicExponent A) : ℝ) : ℂ),
       ((hyperbolicSign A * Real.exp (-hyperbolicExponent A) : ℝ) : ℂ)} ∧
    (∀ n : ℕ, Real.exp (hyperbolicExponent A * (n : ℝ)) ≤ ‖A ^ n‖) := by
  obtain ⟨hg, hc, hsinh, hsum0, hprod0⟩ := hyperbolic_parameter A hgap
  obtain ⟨hsum, hprod, hpabs, hmabs⟩ := hyperbolic_root_pair A hdet hgap
  refine ⟨hg, hsinh, matrix_spectrum_of_root_pair A _ _ hsum hprod, ?_⟩
  intro n
  have hchar :
      (hyperbolicSign A * Real.exp (hyperbolicExponent A)) ^ 2 -
        Matrix.trace A * (hyperbolicSign A * Real.exp (hyperbolicExponent A)) + A.det = 0 := by
    rw [← hsum, ← hprod]
    ring
  have hb := eigenvalue_pow_le_norm A _ hchar n
  rw [hpabs] at hb
  simpa only [mul_comm (hyperbolicExponent A), Real.exp_nat_mul] using hb

/-- The explicit lower bound on the literal exponent gamma, for either sign
of the trace, from the discriminant margin used in Lemma 3.2. -/
theorem hyperbolicExponent_lower (A : Mat2) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1)
    (hgap : 1 + u ^ 2 ≤ (Matrix.trace A / 2) ^ 2) :
    u / 2 ≤ hyperbolicExponent A := by
  let d := |Matrix.trace A / 2|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hd2 : d ^ 2 = (Matrix.trace A / 2) ^ 2 := sq_abs _
  have hd : 1 ≤ d := by nlinarith
  have hn : 0 ≤ d ^ 2 - 1 := by nlinarith
  have hsu : u ≤ Real.sqrt (d ^ 2 - 1) := by
    nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg (d ^ 2 - 1)]
  have hlog : u / 2 ≤ Real.log (1 + u) := by
    calc
      _ ≤ 2 * u / (u + 2) := by
        apply (le_div_iff₀ (by linarith : 0 < u + 2)).mpr
        nlinarith
      _ ≤ _ := Real.le_log_one_add_of_nonneg hu.le
  calc
    _ ≤ Real.log (1 + u) := hlog
    _ ≤ Real.log (d + Real.sqrt (d ^ 2 - 1)) :=
      Real.log_le_log (by linarith) (by linarith)
    _ = _ := rfl
end ACInstability.Transfer
