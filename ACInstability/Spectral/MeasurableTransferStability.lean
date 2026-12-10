/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Spectral.MeasurableInteraction

/-! Uniform complex-transfer inverse bounds up to scale `1/|Im z|`, for
the actual fundamental matrix of every bounded measurable real potential.
The hypothesis is the paper's Euclidean operator norm of the real transfer;
the auxiliary complex row norm is used only inside this proof. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Matrix Matrix.Norms.Operator
namespace ACInstability.Spectral
open ACInstability.GeneralTransfer ACInstability.Transfer

theorem general_transfer_complex_reference_norm_le
    (V : Continuum.BoundedRealPotential) (E C : ℝ)
    (hbound : ∀ x : ℝ, 0≤x → euclideanOpNorm (GeneralTransfer.transfer V E x)≤C)
    (x : ℝ) (hx : 0≤x) :
    ‖GeneralTransfer.algebraTransfer V (E:ℂ) x‖≤2*C := by
  have heq : GeneralTransfer.algebraTransfer V (E:ℂ) x=
      embedRealMatrix (GeneralTransfer.transfer V E x) := by
    ext i j
    exact general_transfer_complex_real_entry V E x hx i j
  rw [heq]
  exact (embedRealMatrix_norm_le _).trans
    (mul_le_mul_of_nonneg_left (hbound x hx) (by norm_num))

theorem measurable_complex_inverse_uniform_bound
    (V : Continuum.BoundedRealPotential) (E C : ℝ) (hC : 0<C)
    (hbound : ∀ x : ℝ, 0≤x → euclideanOpNorm (GeneralTransfer.transfer V E x)≤C) :
    ∃ D : ℝ, 0<D ∧ ∀ ε x : ℝ, 0≤x → |ε| *x≤1 →
      ‖(GeneralTransfer.algebraTransfer V ((E:ℂ)+(ε:ℂ)*Complex.I) x)⁻¹‖≤D := by
  let B := 4*C
  have hB : 0<B := by dsimp [B];positivity
  have hR (x : ℝ) (hx : 0≤x) : ‖GeneralTransfer.algebraTransfer V (E:ℂ) x‖≤B := by
    exact (general_transfer_complex_reference_norm_le V E C hbound x hx).trans
      (by dsimp [B];linarith)
  have hRinv (x : ℝ) (hx : 0≤x) :
      ‖(GeneralTransfer.algebraTransfer V (E:ℂ) x).adjugate‖≤B := by
    have heq : (GeneralTransfer.algebraTransfer V (E:ℂ) x).adjugate=
        (GeneralTransfer.algebraTransfer V (E:ℂ) x)⁻¹ := by
      rw [Matrix.inv_def,algebraTransfer_det V (E:ℂ) x hx]
      simp
    rw [heq]
    exact (complex_inverse_norm_le _ (algebraTransfer_det V (E:ℂ) x hx)).trans
      (by dsimp [B]; linarith [general_transfer_complex_reference_norm_le V E C hbound x hx])
  refine ⟨2*B*Real.exp (B^2),by positivity,?_⟩
  intro ε x hx hscale
  let z : ℂ := (E:ℂ)+(ε:ℂ)*Complex.I
  have hδ : ‖(E:ℂ)-z‖=|ε| := by
    have he : (E:ℂ)-z= -((ε:ℂ)*Complex.I) := by dsimp [z];ring
    rw [he,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  have hq := measurableInteraction_norm_le_exp V (E:ℂ) z B hB.le hR hRinv x hx
  have hexp : B^2*‖(E:ℂ)-z‖*x≤B^2 := by
    rw [hδ]
    have h := mul_le_mul_of_nonneg_left hscale (sq_nonneg B)
    nlinarith
  have hq' : ‖measurableInteraction V (E:ℂ) z x‖≤Real.exp (B^2) :=
    hq.trans (Real.exp_le_exp.mpr hexp)
  have hnorm : ‖GeneralTransfer.algebraTransfer V z x‖≤B*Real.exp (B^2) := by
    rw [← measurableInteraction_recover V (E:ℂ) z x hx]
    exact (norm_mul_le _ _).trans (mul_le_mul (hR x hx) hq' (norm_nonneg _) hB.le)
  exact (complex_inverse_norm_le _ (algebraTransfer_det V z x hx)).trans
    (by nlinarith)
end ACInstability.Spectral
