/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.HalfLineIntegralODE
public import ACInstability.Operators.Continuum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Instances.Matrix

/-! The genuine fundamental integral matrix for a bounded measurable real
potential, in an arbitrary complete real Banach algebra. No continuity of the
potential, cell decomposition, or differential-equation solution is assumed.
Existence and uniqueness come from the Bielecki contraction construction in
`IntegralODE`. The operator row norm is used only to construct the solution;
the resulting matrix and its integral equation are independent of this norm.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator

namespace ACInstability.GeneralTransfer

abbrev Mat (A : Type*) := Matrix (Fin 2) (Fin 2) A

section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local instance matrixComplete : CompleteSpace (Mat A) := by
  letI := PiLp.pseudoMetricSpaceToPi 1 (fun _ : Fin 2 => A)
  exact inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))

/-- The actual first-order Schrödinger coefficient, with algebra-valued energy. -/
def generator (v : ℝ) (e : A) : Mat A := !![0,1;algebraMap ℝ A v-e,0]

theorem matrix_norm_fin_two (T : Mat A) :
    ‖T‖=max (‖T 0 0‖+‖T 0 1‖) (‖T 1 0‖+‖T 1 1‖) := by
  rw [Matrix.linfty_opNorm_def]
  simp [Finset.univ_fin2]

theorem generator_norm_le (v : ℝ) (e : A) :
    ‖generator v e‖≤‖(1:A)‖+|v| * ‖(1:A)‖+‖e‖ := by
  rw [matrix_norm_fin_two]
  change max (‖(0:A)‖+‖(1:A)‖) (‖algebraMap ℝ A v-e‖+‖(0:A)‖)≤_
  simp only [norm_zero,zero_add,add_zero]
  apply max_le
  · nlinarith [norm_nonneg (1:A),abs_nonneg v,norm_nonneg e]
  · calc
      ‖algebraMap ℝ A v-e‖≤‖algebraMap ℝ A v‖+‖e‖ := norm_sub_le _ _
      _=|v| * ‖(1:A)‖+‖e‖ := by rw [Algebra.algebraMap_eq_smul_one,norm_smul,Real.norm_eq_abs]
      _≤‖(1:A)‖+|v| * ‖(1:A)‖+‖e‖ := by linarith [norm_nonneg (1:A)]

def coefficient (V : Continuum.BoundedRealPotential) (e : A) (s : ℝ) :
    Mat A→L[ℝ]Mat A := ContinuousLinearMap.mul ℝ (Mat A) (generator (V s) e)

theorem coefficient_apply (V : Continuum.BoundedRealPotential) (e : A) (s : ℝ) (T : Mat A) :
    coefficient V e s T=generator (V s) e*T := rfl

theorem continuous_generator (e : A) : Continuous (fun v : ℝ => generator v e) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [generator] <;> fun_prop

theorem coefficient_aestronglyMeasurable (V : Continuum.BoundedRealPotential) (e : A) :
    AEStronglyMeasurable (coefficient V e) (volume.restrict (Ici (0:ℝ))) := by
  exact ((ContinuousLinearMap.mul ℝ (Mat A)).continuous.comp_aestronglyMeasurable
    ((continuous_generator e).comp_aestronglyMeasurable V.measurable.aestronglyMeasurable)).restrict

/-- This bound also covers the arbitrary value at zero; it is a construction
bound, not an asserted sharp transfer estimate. -/
def coefficientBound (V : Continuum.BoundedRealPotential) (e : A) : ℝ :=
  ‖(1:A)‖+((V.bound:ℝ)+|V 0|)*‖(1:A)‖+‖e‖

theorem coefficientBound_nonneg (V : Continuum.BoundedRealPotential) (e : A) :
    0≤coefficientBound V e := by unfold coefficientBound; positivity

theorem coefficient_ae_bound (V : Continuum.BoundedRealPotential) (e : A) :
    ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖coefficient V e s‖≤coefficientBound V e := by
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  have hv : |V s|≤(V.bound:ℝ)+|V 0| := by
    rcases eq_or_lt_of_le hs with h | h
    · subst s; exact le_add_of_nonneg_left V.bound.property
    · exact (V.abs_le s h).trans (le_add_of_nonneg_right (abs_nonneg _))
  exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ (Mat A) _).trans
    ((generator_norm_le (V s) e).trans
      (by dsimp [coefficientBound]; nlinarith [norm_nonneg (1:A)]))

/-- The actual fundamental matrix, normalized to the identity at zero. -/
def algebraTransfer (V : Continuum.BoundedRealPotential) (e : A) (x : ℝ) : Mat A :=
  IntegralODE.halfLineSolution (coefficientBound_nonneg V e) (coefficient V e)
    (coefficient_aestronglyMeasurable V e) (coefficient_ae_bound V e) 1 x

theorem algebraTransfer_zero (V : Continuum.BoundedRealPotential) (e : A) :
    algebraTransfer V e 0=1 :=
  IntegralODE.halfLineSolution_initial _ _ _ _ _

theorem algebraTransfer_continuousOn (V : Continuum.BoundedRealPotential) (e : A) :
    ContinuousOn (algebraTransfer V e) (Ici (0:ℝ)) :=
  IntegralODE.halfLineSolution_continuousOn _ _ _ _ _

theorem algebraTransfer_integral_eq (V : Continuum.BoundedRealPotential) (e : A)
    (x : ℝ) (hx : 0≤x) :
    algebraTransfer V e x=1+∫ s in 0..x, generator (V s) e*algebraTransfer V e s :=
  IntegralODE.halfLineSolution_integral_eq _ _ _ _ _ x hx

theorem algebraTransfer_hasDerivAt_ae (V : Continuum.BoundedRealPotential) (e : A) :
    ∀ᵐ x : ℝ, 0<x → HasDerivAt (algebraTransfer V e)
      (generator (V x) e*algebraTransfer V e x) x :=
  IntegralODE.halfLineSolution_hasDerivAt_ae _ _ _ _ _

end Algebra

section Map
variable {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

local instance matrixCompleteA : CompleteSpace (Mat A) := by
  letI := PiLp.pseudoMetricSpaceToPi 1 (fun _ : Fin 2 => A)
  exact inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → A))
local instance matrixCompleteB : CompleteSpace (Mat B) := by
  letI := PiLp.pseudoMetricSpaceToPi 1 (fun _ : Fin 2 => B)
  exact inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → B))

def matrixMap (f : A→ₐ[ℝ]B) (hf : Continuous f) : Mat A→L[ℝ]Mat B :=
  ⟨f.mapMatrix.toLinearMap,continuous_id.matrix_map hf⟩

theorem matrixMap_apply (f : A→ₐ[ℝ]B) (hf : Continuous f) (T : Mat A) :
    matrixMap f hf T=f.mapMatrix T := rfl

theorem map_generator (f : A→ₐ[ℝ]B) (v : ℝ) (e : A) :
    f.mapMatrix (generator v e)=generator v (f e) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [AlgHom.mapMatrix_apply,generator]

/-- Continuous algebra maps preserve the actual measurable-coefficient
fundamental matrix. This includes energy evaluation and functional calculus. -/
theorem map_algebraTransfer (f : A→ₐ[ℝ]B) (hf : Continuous f)
    (V : Continuum.BoundedRealPotential) (e : A) (x : ℝ) (hx : 0≤x) :
    f.mapMatrix (algebraTransfer V e x)=algebraTransfer V (f e) x := by
  have hL (s : ℝ) (_hs : 0≤s) (T : Mat A) :
      matrixMap f hf (coefficient V e s T)=coefficient V (f e) s (matrixMap f hf T) := by
    change f.mapMatrix (generator (V s) e*T)=generator (V s) (f e)*f.mapMatrix T
    rw [map_mul,map_generator]
  have hm := IntegralODE.halfLineSolution_map
    (coefficientBound_nonneg V e) (coefficientBound_nonneg V (f e))
    (coefficient V e) (coefficient V (f e))
    (coefficient_aestronglyMeasurable V e) (coefficient_ae_bound V e)
    (coefficient_aestronglyMeasurable V (f e)) (coefficient_ae_bound V (f e))
    (matrixMap f hf) hL 1 x hx
  simpa only [matrixMap_apply,map_one,algebraTransfer] using hm

end Map

/-- The real fundamental transfer matrix for the actual bounded potential. -/
abbrev transfer (V : Continuum.BoundedRealPotential) (E x : ℝ) : Mat ℝ :=
  algebraTransfer V E x

end ACInstability.GeneralTransfer
