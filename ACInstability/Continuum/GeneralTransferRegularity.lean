/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.GeneralTransfer
public import ACInstability.Continuum.IntegralRegularity
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Absolute continuity and determinant one for the genuine fundamental
matrix with bounded measurable coefficients. The determinant is absolutely
continuous and has zero derivative almost everywhere, so the a.e. FTC proves
the exact identity from its normalization at zero. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator
namespace ACInstability.GeneralTransfer

variable {𝕜 : Type*} [RCLike 𝕜]

local instance matrixCompleteRegularity : CompleteSpace (Mat 𝕜) := by
  letI := PiLp.pseudoMetricSpaceToPi 1 (fun _ : Fin 2 => 𝕜)
  exact inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → 𝕜))

def entryCLM (i j : Fin 2) : Mat 𝕜→L[ℝ]𝕜 where
  toFun T := T i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

theorem algebraTransfer_absolutelyContinuous (V : Continuum.BoundedRealPotential)
    (e : 𝕜) (R : ℝ) (hR : 0≤R) :
    AbsolutelyContinuousOnInterval (algebraTransfer V e) 0 R :=
  IntegralODE.halfLineSolution_absolutelyContinuous _ _ _ _ _ R hR

theorem algebraTransfer_entry_absolutelyContinuous (V : Continuum.BoundedRealPotential)
    (e : 𝕜) (R : ℝ) (hR : 0≤R) (i j : Fin 2) :
    AbsolutelyContinuousOnInterval (fun x => algebraTransfer V e x i j) 0 R :=
  (entryCLM (𝕜:=𝕜) i j).lipschitz.comp_absolutelyContinuousOnInterval
    (algebraTransfer_absolutelyContinuous V e R hR)

theorem algebraTransfer_det_absolutelyContinuous (V : Continuum.BoundedRealPotential)
    (e : 𝕜) (R : ℝ) (hR : 0≤R) :
    AbsolutelyContinuousOnInterval (fun x => (algebraTransfer V e x).det) 0 R := by
  have h00 := algebraTransfer_entry_absolutelyContinuous V e R hR 0 0
  have h01 := algebraTransfer_entry_absolutelyContinuous V e R hR 0 1
  have h10 := algebraTransfer_entry_absolutelyContinuous V e R hR 1 0
  have h11 := algebraTransfer_entry_absolutelyContinuous V e R hR 1 1
  convert (h00.smul h11).sub (h01.smul h10) using 1
  ext x
  simp [Matrix.det_fin_two,Pi.smul_apply,smul_eq_mul]

theorem algebraTransfer_det_hasDerivAt_zero_ae (V : Continuum.BoundedRealPotential)
    (e : 𝕜) :
    ∀ᵐ x : ℝ, 0<x → HasDerivAt (fun t => (algebraTransfer V e t).det) 0 x := by
  filter_upwards [algebraTransfer_hasDerivAt_ae V e] with x hx hxp
  have hentry (i j : Fin 2) :=
    ((entryCLM (𝕜:=𝕜) i j).hasFDerivAt).comp_hasDerivAt x (hx hxp)
  have hh := ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have hz : (entryCLM (𝕜:=𝕜) 0 0 (generator (V x) e*algebraTransfer V e x))*
        algebraTransfer V e x 1 1+
      algebraTransfer V e x 0 0*
        (entryCLM (𝕜:=𝕜) 1 1 (generator (V x) e*algebraTransfer V e x))-
      ((entryCLM (𝕜:=𝕜) 0 1 (generator (V x) e*algebraTransfer V e x))*
        algebraTransfer V e x 1 0+
       algebraTransfer V e x 0 1*
        (entryCLM (𝕜:=𝕜) 1 0 (generator (V x) e*algebraTransfer V e x)))=0 := by
    simp [entryCLM,generator,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
      Matrix.vecMul,dotProduct]
    <;> ring
  simp only [Matrix.det_fin_two]
  convert hh using 1
  · ext t; rfl
  · exact hz.symm

theorem algebraTransfer_det (V : Continuum.BoundedRealPotential) (e : 𝕜)
    (x : ℝ) (hx : 0≤x) : (algebraTransfer V e x).det=1 := by
  have hAC := algebraTransfer_det_absolutelyContinuous V e x hx
  have hd : ∀ᵐ t : ℝ, t∈uIcc (0:ℝ) x →
      HasDerivAt (fun s => (algebraTransfer V e s).det) 0 t := by
    filter_upwards [algebraTransfer_det_hasDerivAt_zero_ae V e,
      (show ∀ᵐ t : ℝ, t≠0 from by rw [ae_iff]; simp)] with t ht ht0 htx
    rw [uIcc_of_le hx] at htx
    exact ht (lt_of_le_of_ne htx.1 (Ne.symm ht0))
  obtain ⟨C,hC⟩ := hAC.const_of_ae_hasDerivAt_zero hd
  have h0 := hC 0 (by rw [uIcc_of_le hx]; exact ⟨le_rfl,hx⟩)
  have hxx := hC x (by rw [uIcc_of_le hx]; exact ⟨hx,le_rfl⟩)
  rw [algebraTransfer_zero,Matrix.det_one] at h0
  exact hxx.trans h0.symm

theorem transfer_det (V : Continuum.BoundedRealPotential) (E x : ℝ) (hx : 0≤x) :
    (transfer V E x).det=1 := algebraTransfer_det V E x hx
end ACInstability.GeneralTransfer
