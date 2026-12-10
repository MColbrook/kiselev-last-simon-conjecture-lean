/-
Copyright (c) 2026 Matthew J. Colbrook.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ACInstability.CellAlgebra
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Actual constant-coefficient Schrödinger fundamental matrices, acting on the
column `(u,u')`. The matrix exponential is Mathlib's convergent series, and
the differential equation and its uniqueness are proved below. Its use of
the row-sum matrix norm supplies a Banach-algebra instance only; no estimate
in the paper's Euclidean operator norm is inferred from that norm.

The scalar field may be real or complex, so the same construction applies
to the nonreal energies used in the Weyl resolvent.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped Matrix Matrix.Norms.Operator
open NormedSpace

namespace ACInstability.ContinuumTransfer

variable {𝕜 : Type*} [RCLike 𝕜]

abbrev Mat (𝕜 : Type*) := Matrix (Fin 2) (Fin 2) 𝕜

/-- The first-order equation for `-u'' + v u = E u`. -/
@[expose] def generator (v E : 𝕜) : Mat 𝕜 := !![0, 1; v-E, 0]

/-- The actual fundamental solution over real distance `t` in a constant cell. -/
@[expose] def constantTransfer (v E : 𝕜) (t : ℝ) : Mat 𝕜 := exp (t • generator v E)

@[simp] theorem constantTransfer_zero (v E : 𝕜) :
    constantTransfer v E 0 = 1 := by
  simp [constantTransfer]

theorem constantTransfer_hasDerivAt (v E : 𝕜) (t : ℝ) :
    HasDerivAt (constantTransfer v E)
      (generator v E * constantTransfer v E t) t := by
  exact hasDerivAt_exp_smul_const' (generator v E) t

theorem constantTransfer_hasDerivAt_right (v E : 𝕜) (t : ℝ) :
    HasDerivAt (constantTransfer v E)
      (constantTransfer v E t * generator v E) t := by
  exact hasDerivAt_exp_smul_const (generator v E) t

theorem constantTransfer_add (v E : 𝕜) (s t : ℝ) :
    constantTransfer v E (s+t) =
      constantTransfer v E s * constantTransfer v E t := by
  unfold constantTransfer
  rw [add_smul]
  apply Matrix.exp_add_of_commute
  exact (Commute.refl (generator v E)).smul_left s |>.smul_right t

theorem constantTransfer_mul_neg (v E : 𝕜) (t : ℝ) :
    constantTransfer v E t * constantTransfer v E (-t) = 1 := by
  rw [← constantTransfer_add]
  simp

theorem constantTransfer_neg_mul (v E : 𝕜) (t : ℝ) :
    constantTransfer v E (-t) * constantTransfer v E t = 1 := by
  rw [← constantTransfer_add]
  simp

theorem constantTransfer_continuous (v E : 𝕜) :
    Continuous (constantTransfer v E) :=
  continuous_iff_continuousAt.mpr fun t =>
    (constantTransfer_hasDerivAt v E t).continuousAt

/-- Uniqueness for the actual matrix initial-value problem, proved with an
integrating factor and the derivative-zero theorem. -/
theorem eq_constantTransfer_of_ode (v E : 𝕜) (F : ℝ → Mat 𝕜)
    (hF : ∀ t, HasDerivAt F (generator v E * F t) t) (h0 : F 0 = 1) :
    F = constantTransfer v E := by
  let A := generator v E
  let G : ℝ → Mat 𝕜 := fun t => exp (t • (-A)) * F t
  have hG (t : ℝ) : HasDerivAt G 0 t := by
    have h := (hasDerivAt_exp_smul_const (-A) t).mul (hF t)
    change HasDerivAt (fun s => exp (s • (-A)) * F s) _ t at h
    simpa only [G, A, mul_assoc, mul_neg, neg_mul, neg_add_cancel] using h
  have hc (t : ℝ) : G t = 1 := by
    have hz := is_const_of_deriv_eq_zero
      (fun x => (hG x).differentiableAt) (fun x => (hG x).deriv) t 0
    simpa [G, h0] using hz
  funext t
  have h := congrArg (fun M => constantTransfer v E t * M) (hc t)
  have hn : exp (t • (-A)) = constantTransfer v E (-t) := by
    simp [constantTransfer, A]
  simpa only [G, hn, ← mul_assoc, constantTransfer_mul_neg, one_mul, mul_one] using h

/-- Entrywise differentiation without assuming a particular matrix norm. -/
theorem hasDerivAt_finTwoMatrix
    {a b c d : ℝ → 𝕜} {a' b' c' d' : 𝕜} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s => !![a s, b s; c s, d s]) !![a', b'; c', d'] t := by
  let e00 : Mat 𝕜 := !![1, 0; 0, 0]
  let e01 : Mat 𝕜 := !![0, 1; 0, 0]
  let e10 : Mat 𝕜 := !![0, 0; 1, 0]
  let e11 : Mat 𝕜 := !![0, 0; 0, 1]
  have assemble (w x y z : 𝕜) :
      w • e00 + x • e01 + y • e10 + z • e11 = !![w, x; y, z] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]
  have h := (((ha.smul_const e00).add (hb.smul_const e01)).add
    (hc.smul_const e10)).add (hd.smul_const e11)
  change HasDerivAt (fun s => a s • e00 + b s • e01 + c s • e10 + d s • e11) _ t at h
  simpa only [assemble] using h

/-- The trigonometric matrix from the source solves the free Schrödinger ODE. -/
theorem continuumFree_hasDerivAt (k t : ℝ) (hk : k ≠ 0) :
    HasDerivAt (continuumFree k)
      (generator 0 (k^2) * continuumFree k t) t := by
  have hkt := (hasDerivAt_id t).const_mul k
  have hc : HasDerivAt (fun s => Real.cos (k*s)) (-Real.sin (k*t)*k) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (k*t)).comp t hkt
  have hs : HasDerivAt (fun s => Real.sin (k*s)) (Real.cos (k*t)*k) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (k*t)).comp t hkt
  have hmat : HasDerivAt (continuumFree k)
      !![-Real.sin (k*t)*k, (Real.cos (k*t)*k)/k;
        -k*(Real.cos (k*t)*k), -Real.sin (k*t)*k] t :=
    hasDerivAt_finTwoMatrix hc (hs.div_const k) (hs.const_mul (-k)) hc
  have hder : generator 0 (k^2) * continuumFree k t =
      !![-Real.sin (k*t)*k, (Real.cos (k*t)*k)/k;
        -k*(Real.cos (k*t)*k), -Real.sin (k*t)*k] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [generator, continuumFree, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp
  rw [hder]
  exact hmat

/-- The source matrix is identified with the unique analytic fundamental
solution, including its initial-value normalization. -/
theorem constantTransfer_eq_continuumFree (k t : ℝ) (hk : k ≠ 0) :
    constantTransfer 0 (k^2) t = continuumFree k t := by
  have h := eq_constantTransfer_of_ode 0 (k^2) (continuumFree k)
    (fun s => continuumFree_hasDerivAt k s hk) (by ext i j; fin_cases i <;>
      fin_cases j <;> simp [continuumFree])
  exact (congrFun h t).symm

theorem generator_energy_shift (v E : 𝕜) :
    generator v E = generator 0 (E-v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [generator]

theorem constantTransfer_energy_shift (v E : 𝕜) (t : ℝ) :
    constantTransfer v E t = constantTransfer 0 (E-v) t := by
  simp only [constantTransfer, generator_energy_shift v E]

/-- A positive-energy constant barrier cell is the same actual solution as
the source's matrix at the shifted wavenumber. -/
theorem constantTransfer_eq_continuumFree_shift (v E k t : ℝ)
    (hk : k ≠ 0) (hE : E-v = k^2) :
    constantTransfer v E t = continuumFree k t := by
  rw [constantTransfer_energy_shift, hE, constantTransfer_eq_continuumFree k t hk]

end ACInstability.ContinuumTransfer
