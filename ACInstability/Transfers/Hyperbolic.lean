module
public import ACInstability.Transfers.Metric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Quantitative hyperbolic growth for real determinant-one 2×2 matrices.
This proves the spectral-radius step in the gap lemma using actual real
eigenvectors and the induced Euclidean operator norm. -/

public noncomputable section
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace
namespace ACInstability.Transfer

theorem eigenvector_of_quadratic_root (A : Mat2) (m : ℝ)
    (hchar : m^2-Matrix.trace A*m+A.det=0) :
    ∃ x : Plane, x ≠ 0 ∧ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A x = m • x := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two] at hchar
  by_cases hb : A 0 1 = 0
  · simp only [hb, zero_mul, sub_zero] at hchar
    by_cases hd : m=A 1 1
    · refine ⟨WithLp.toLp 2 ![0,1], ?_, ?_⟩
      · intro hz
        have h := congrArg (fun x : Plane=>x 1) hz
        simpa using h
      · rw [Matrix.toEuclideanCLM_toLp]
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb, hd]
    · have hf : (m-A 0 0)*(m-A 1 1)=0 := by nlinarith [hchar]
      have ha : m=A 0 0 := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr hd))
      refine ⟨WithLp.toLp 2 ![A 0 0-A 1 1,A 1 0], ?_, ?_⟩
      · intro hz
        have h := congrArg (fun x : Plane=>x 0) hz
        have hz' : A 0 0-A 1 1=0 := by simpa using h
        exact hd (by rw [ha, sub_eq_zero.mp hz'])
      · rw [Matrix.toEuclideanCLM_toLp]
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb, ha]
        all_goals ring
  · refine ⟨WithLp.toLp 2 ![A 0 1,m-A 0 0], ?_, ?_⟩
    · intro hz
      have h := congrArg (fun x : Plane=>x 0) hz
      exact hb (by simpa using h)
    · rw [Matrix.toEuclideanCLM_toLp]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      all_goals nlinarith [hchar]

theorem eigenvalue_pow_le_norm (A : Mat2) (m : ℝ)
    (hchar : m^2-Matrix.trace A*m+A.det=0) (n : ℕ) : |m|^n ≤ ‖A^n‖ := by
  obtain ⟨x,hx,hm⟩ := eigenvector_of_quadratic_root A m hchar
  have hpow : ∀ n : ℕ, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A^n) x = m^n • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, hm, smul_smul, pow_succ']
      congr 1
      ring
  have h := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (A^n)).le_opNorm x
  rw [hpow, norm_smul, norm_pow, Real.norm_eq_abs] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp h

theorem norm_neg_matrix_pow (A : Mat2) (n : ℕ) : ‖(-A)^n‖ = ‖A^n‖ := by
  rw [← neg_one_smul ℝ A, smul_pow, norm_smul, norm_pow]
  simp

/-- A completely explicit positive-trace hyperbolic growth estimate. -/
theorem hyperbolic_power_lower_nonneg_trace (A : Mat2) (u : ℝ)
    (hdet : A.det=1) (hu : 0<u) (hu1 : u≤1) (htrace : 0≤Matrix.trace A/2)
    (hgap : 1+u^2≤(Matrix.trace A/2)^2) (n : ℕ) :
    Real.exp ((u/2)*(n:ℝ)) ≤ ‖A^n‖ := by
  let d := Matrix.trace A/2
  have hd : 1≤d := by dsimp [d]; nlinarith
  have hnon : 0≤d^2-1 := by nlinarith
  have hs := Real.sq_sqrt hnon
  have hs0 := Real.sqrt_nonneg (d^2-1)
  have hsu : u≤Real.sqrt (d^2-1) := by dsimp [d] at hs; nlinarith
  let m := d+Real.sqrt (d^2-1)
  have hchar : m^2-Matrix.trace A*m+A.det=0 := by
    have ht : Matrix.trace A=2*d := by dsimp [d]; ring
    rw [ht, hdet]
    dsimp [m]
    nlinarith
  have hm : 1+u≤|m| := by dsimp [m]; exact (by linarith : 1+u≤d+Real.sqrt (d^2-1)).trans (le_abs_self _)
  have hlog : u/2≤Real.log (1+u) := by
    calc
      u/2 ≤ 2*u/(u+2) := by
        apply (le_div_iff₀ (by linarith : 0<u+2)).2
        nlinarith
      _ ≤ Real.log (1+u) := Real.le_log_one_add_of_nonneg hu.le
  calc
    Real.exp ((u/2)*(n:ℝ)) ≤ Real.exp ((n:ℝ)*Real.log (1+u)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [(by positivity : (0:ℝ)≤(n:ℝ))]
    _ = (1+u)^n := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ |m|^n := pow_le_pow_left₀ (by linarith) hm n
    _ ≤ ‖A^n‖ := eigenvalue_pow_le_norm A m hchar n

/-- The actual spectral-radius growth bound used by Lemma 3.2, for either sign
of the trace. `u` can be chosen as a fixed positive multiple of the barrier
height once the discriminant margin is established uniformly on energies. -/
theorem hyperbolic_power_lower (A : Mat2) (u : ℝ)
    (hdet : A.det=1) (hu : 0<u) (hu1 : u≤1)
    (hgap : 1+u^2≤(Matrix.trace A/2)^2) (n : ℕ) :
    Real.exp ((u/2)*(n:ℝ)) ≤ ‖A^n‖ := by
  by_cases ht : 0≤Matrix.trace A/2
  · exact hyperbolic_power_lower_nonneg_trace A u hdet hu hu1 ht hgap n
  · have hdet' : (-A).det=1 := by simp [Matrix.det_neg, hdet]
    have ht' : 0≤Matrix.trace (-A)/2 := by rw [Matrix.trace_neg]; linarith
    have hg' : 1+u^2≤(Matrix.trace (-A)/2)^2 := by
      simpa only [Matrix.trace_neg, neg_div, neg_sq] using hgap
    simpa only [norm_neg_matrix_pow] using
      hyperbolic_power_lower_nonneg_trace (-A) u hdet' hu hu1 ht' hg' n
end ACInstability.Transfer

