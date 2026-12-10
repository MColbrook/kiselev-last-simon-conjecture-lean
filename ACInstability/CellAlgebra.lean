module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
Exact cell algebra from Section 3 of `ac_instability.tex`.
Matrices act on columns, rotations are anticlockwise, and no matrix norm is
introduced here. In particular these claims do not silently use Mathlib's
entrywise matrix norm in place of the paper's Euclidean operator norm.
The determinant and trigonometric identities are reused from Mathlib.
-/

public noncomputable section

namespace ACInstability

/-- Anticlockwise rotation on the Euclidean plane. -/
@[expose] def rotation (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

/-- One free discrete transfer step at energy `E`, acting on `(u₁,u₀)`. -/
@[expose] def discreteFree (E : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E, -1; 1, 0]

/-- The energy-dependent basis in equation `eq:discrete-normalisation`. -/
@[expose] def discreteBasis (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos k, -Real.sin k; 1, 0]

/-- The lower triangular unit shear. -/
@[expose] def shear (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; a, 1]

/-- The free continuum transfer over distance `t` with nonzero wavenumber `k`.
At `k = 0` the physical transfer has upper-right entry `t`. -/
@[expose] def continuumFree (k t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (k*t), Real.sin (k*t)/k; -k*Real.sin (k*t), Real.cos (k*t)]

/-- The continuum basis `diag(1,-k)` in equation `eq:continuum-normalisation`. -/
@[expose] def continuumBasis (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -k]

/-- The symmetric matrix `-J(N - (tr N)/2 I)`, for `N = !![a,b;c,d]`.
Dividing this by `sin θ` gives the metric used in Lemma 3.1. -/
@[expose] def invariantForm (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c, (d-a)/((2:ℕ):ℝ); (d-a)/((2:ℕ):ℝ), -b]

/-- Mathlib's Pythagorean identity proves the rotation determinant exactly. -/
theorem rotation_det (t : ℝ) : (rotation t).det = 1 := by
  simp only [rotation, Matrix.det_fin_two_of]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem discreteFree_det (E : ℝ) : (discreteFree E).det = 1 := by
  simp [discreteFree, Matrix.det_fin_two_of]

theorem discreteBasis_det (k : ℝ) : (discreteBasis k).det = Real.sin k := by
  simp [discreteBasis, Matrix.det_fin_two_of]

/-- Free discrete conjugacy, without hiding an inverse/nonzero determinant. -/
theorem discrete_free_conjugacy (k : ℝ) :
    discreteFree (2 * Real.cos k) * discreteBasis k =
      discreteBasis k * rotation k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [discreteFree, discreteBasis, rotation]
  all_goals nlinarith [Real.sin_sq_add_cos_sq k]

/-- The barrier shear identity underlying the discrete normalisation formula. -/
theorem discrete_barrier_conjugacy (k l : ℝ) (hk : Real.sin k ≠ 0) :
    discreteFree (2 * Real.cos k - l) * discreteBasis k =
      discreteBasis k * shear (l / Real.sin k) * rotation k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [discreteFree, discreteBasis, shear, rotation]
  all_goals field_simp
  all_goals nlinarith [Real.sin_sq_add_cos_sq k]

/-- Exact half-trace of the normalised discrete period. -/
theorem shear_rotation_half_trace (a t : ℝ) :
    (Matrix.trace (shear a * rotation t)) / 2 =
      Real.cos t - (a/2) * Real.sin t := by
  simp [shear, rotation, Matrix.trace_fin_two]
  ring

/-- The determinant of the explicit continuum solution matrix. -/
theorem continuumFree_det (k t : ℝ) (hk : k ≠ 0) : (continuumFree k t).det = 1 := by
  simp only [continuumFree, Matrix.det_fin_two_of]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (k*t)]

/-- Free continuum conjugacy with the paper's negative second basis vector. -/
theorem continuum_free_conjugacy (k t : ℝ) (hk : k ≠ 0) :
    continuumFree k t * continuumBasis k = continuumBasis k * rotation (k*t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [continuumFree, continuumBasis, rotation]
  all_goals field_simp

/-- Half-trace in Section 3.2 for nonzero free and barrier wavenumbers. -/
theorem continuum_period_half_trace (k h t : ℝ) (hk : k ≠ 0) (hh : h ≠ 0) :
    Matrix.trace (continuumFree h 1 * continuumFree k t) / 2 =
      Real.cos (k*t) * Real.cos h -
        ((k/h + h/k)/2) * Real.sin (k*t) * Real.sin h := by
  simp [continuumFree, Matrix.trace_fin_two]
  field_simp [hk, hh]
  ring

/-- Algebraic covariance of the invariant quadratic form for any real 2×2 matrix. -/
theorem invariantForm_covariant (a b c d : ℝ) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ).transpose *
        invariantForm a b c d * !![a,b;c,d] =
      (a*d-b*c) • invariantForm a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [invariantForm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  all_goals ring

/-- Exact invariant-form identity; with determinant one the form is preserved. -/
theorem invariantForm_preserved (a b c d : ℝ) (hdet : a*d-b*c=1) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ).transpose *
        invariantForm a b c d * !![a,b;c,d] = invariantForm a b c d := by
  rw [invariantForm_covariant, hdet, one_smul]
/-- The metric formula gives `sin θ I` on a rotation, before division. -/
theorem invariantForm_rotation (t : ℝ) :
    invariantForm (Real.cos t) (-Real.sin t) (Real.sin t) (Real.cos t) =
      Real.sin t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [invariantForm]

/-- Rational algebra plus Pythagoras yields the continuum amplitude identity.
`h²=k²-l` corresponds to `h=κ`, `k²=E`, `l=λ` in the paper. -/
theorem continuum_amplitude_identity (k h l : ℝ) (hk : k ≠ 0) (hh : h ≠ 0)
    (henergy : h^2 = k^2-l) :
    (Real.cos h)^2 + (((k/h+h/k)/2)^2) * (Real.sin h)^2 =
      1 + l^2 * (Real.sin h)^2 / (4*k^2*h^2) := by
  have htrig := Real.sin_sq_add_cos_sq h
  rw [show l = k^2-h^2 by linarith]
  field_simp
  linear_combination 16*k^2*h^2*htrig

/-- Rotations compose by addition of their angles. -/
theorem rotation_add (s t : ℝ) : rotation s * rotation t = rotation (s+t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation, Real.cos_add, Real.sin_add] <;> ring

/-- Exact conjugacy across any number of free discrete sites. -/
theorem discrete_free_power_conjugacy (k : ℝ) (n : ℕ) :
    discreteFree (2*Real.cos k)^n * discreteBasis k =
      discreteBasis k * rotation ((n:ℝ)*k) := by
  induction n with
  | zero =>
    have hzero : rotation 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rotation]
    simp [hzero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    calc
      discreteFree (2*Real.cos k)^(n+1) * discreteBasis k =
          discreteFree (2*Real.cos k)^n *
            (discreteFree (2*Real.cos k) * discreteBasis k) := by rw [pow_succ, mul_assoc]
      _ = discreteFree (2*Real.cos k)^n * (discreteBasis k * rotation k) := by
        rw [discrete_free_conjugacy]
      _ = (discreteFree (2*Real.cos k)^n * discreteBasis k) * rotation k := by
        rw [mul_assoc]
      _ = (discreteBasis k * rotation ((n:ℝ)*k)) * rotation k := by rw [ih]
      _ = discreteBasis k * rotation ((n:ℝ)*k+k) := by rw [mul_assoc, rotation_add]

/-- Full discrete period normalisation, with `q=n+1` sites and the barrier last.
The nonsingular change of coordinates is written without an inverse so its
nonzero-sine hypothesis and multiplication order are visible. -/
theorem discrete_period_conjugacy (k l : ℝ) (n : ℕ) (hk : Real.sin k ≠ 0) :
    (discreteFree (2*Real.cos k-l) * discreteFree (2*Real.cos k)^n) * discreteBasis k =
      (discreteBasis k * shear (l/Real.sin k)) * rotation (((n:ℝ)+1)*k) := by
  rw [mul_assoc, discrete_free_power_conjugacy, ← mul_assoc, discrete_barrier_conjugacy k l hk]
  rw [mul_assoc, rotation_add]
  congr 2
  ring

/-- Every discrete period has determinant one, including a nonzero barrier. -/
theorem discrete_period_det (E l : ℝ) (n : ℕ) :
    (discreteFree (E-l) * discreteFree E^n).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_pow, discreteFree_det, discreteFree_det]
  simp

end ACInstability




