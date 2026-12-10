/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Spectral.MeasurableTransferVectors
public import ACInstability.Spectral.ContinuumTransferMoment

/-! Uniform genuine squared-transfer moments for every bounded measurable
potential. The elementary moment/norm proof is reused from this project's
ContinuumTransferMoment module, with its step columns replaced by the
proved general measurable-coefficient Borel transfer columns. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set
open scoped InnerProductSpace LinearPMap Matrix Matrix.Norms.L2Operator
namespace ACInstability.Spectral
open ACInstability.Continuum

theorem general_commonWeylMeasure_dirichlet_entry_moment
    (V : BoundedRealPotential)
    (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) :
    (∫ E in Icc (-R) R,
      ‖GeneralTransfer.algebraTransfer V (E : ℂ) x i 1‖^2 ∂commonWeylMeasure V) ≤
        continuumEntryMomentBound V R := by
  have hm := (weylCayley V).compact_boundary_moment_le (commonWeylMeasure V)
    (weylSolution V Complex.I) (commonWeylMeasure_le V) R hR
    (fun E : ℝ => GeneralTransfer.algebraTransfer V (E : ℂ) x i 1)
    (general_transfer_complex_entry_continuous V x hx i 1)
  rw [← (weylCayley V).generalCompactTransfer_apply_boundaryVector V R hR x hx i 1] at hm
  have hp := general_dirichlet_band_pair_eq_borel_transfer V R hR x hx
  fin_cases i
  · have he := congrArg (fun p : HalfLineL2×HalfLineL2 => ‖p.1‖^2) hp
    dsimp only at he
    have hn := (weylCayley V).norm_bandEvaluationVector_le
      (boundary := .dirichlet) (V := V) R hR x.toNNReal
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖boundaryLift‖*(3+2*(R+(V.bound:ℝ))))).mpr hn
    exact hm.trans (he.symm.le.trans (hs.trans (le_add_of_nonneg_right (sq_nonneg _))))
  · have he := congrArg (fun p : HalfLineL2×HalfLineL2 => ‖p.2‖^2) hp
    dsimp only at he
    have hn := (weylCayley V).norm_bandDerivativeVector_le
      (boundary := .dirichlet) (V := V) R hR x.toNNReal
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖boundaryLift‖*(2+3*(R+(V.bound:ℝ))))).mpr hn
    exact hm.trans (he.symm.le.trans (hs.trans (le_add_of_nonneg_left (sq_nonneg _))))

theorem general_commonWeylMeasure_neumann_entry_moment
    (V : BoundedRealPotential)
    (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) :
    (∫ E in Icc (-R) R,
      ‖GeneralTransfer.algebraTransfer V (E : ℂ) x i 0‖^2 ∂commonWeylMeasure V) ≤
        continuumEntryMomentBound V R := by
  have hm := (robinWeylCayley V 0).compact_boundary_moment_le (commonWeylMeasure V)
    (robinWeylSolution V 0 Complex.I) (commonWeylMeasure_le_neumann V) R hR
    (fun E : ℝ => GeneralTransfer.algebraTransfer V (E : ℂ) x i 0)
    (general_transfer_complex_entry_continuous V x hx i 0)
  rw [← (robinWeylCayley V 0).generalCompactTransfer_apply_boundaryVector V R hR x hx i 0] at hm
  have hp := general_neumann_band_pair_eq_borel_transfer V R hR x hx
  fin_cases i
  · have he := congrArg (fun p : HalfLineL2×HalfLineL2 => ‖p.1‖^2) hp
    dsimp only at he
    have hn := (robinWeylCayley V 0).norm_bandEvaluationVector_le
      (boundary := .robin 0) (V := V) R hR x.toNNReal
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖boundaryLift‖*(3+2*(R+(V.bound:ℝ))))).mpr hn
    exact hm.trans (he.symm.le.trans (hs.trans (le_add_of_nonneg_right (sq_nonneg _))))
  · have he := congrArg (fun p : HalfLineL2×HalfLineL2 => ‖p.2‖^2) hp
    dsimp only at he
    have hn := (robinWeylCayley V 0).norm_bandDerivativeVector_le
      (boundary := .robin 0) (V := V) R hR x.toNNReal
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖boundaryLift‖*(2+3*(R+(V.bound:ℝ))))).mpr hn
    exact hm.trans (he.symm.le.trans (hs.trans (le_add_of_nonneg_left (sq_nonneg _))))

theorem general_commonWeylMeasure_continuum_entry_moment
    (V : BoundedRealPotential)
    (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) (i j : Fin 2) :
    (∫ E in Icc (-R) R, (GeneralTransfer.transfer V E x i j)^2 ∂commonWeylMeasure V) ≤
      continuumEntryMomentBound V R := by
  simp_rw [← general_transfer_entry_norm_sq V _ x hx]
  fin_cases j
  · exact general_commonWeylMeasure_neumann_entry_moment V R hR x hx i
  · exact general_commonWeylMeasure_dirichlet_entry_moment V R hR x hx i

theorem general_commonWeylMeasure_transfer_integrable
    (V : BoundedRealPotential) (R x : ℝ) (hx : 0≤x) :
    IntegrableOn (fun E : ℝ => ‖GeneralTransfer.transfer V E x‖^2)
      (Icc (-R) R) (commonWeylMeasure V) :=
  ((general_transfer_energy_continuous V x hx).norm.pow 2).integrableOn_Icc

theorem general_commonWeylMeasure_transfer_moment
    (V : BoundedRealPotential)
    (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) :
    (∫ E in Icc (-R) R, ‖GeneralTransfer.transfer V E x‖^2 ∂commonWeylMeasure V) ≤
      continuumMomentBound V R := by
  have hc := general_transfer_energy_continuous V x hx
  have he (i j : Fin 2) : IntegrableOn
      (fun E : ℝ => (GeneralTransfer.transfer V E x i j)^2) (Icc (-R) R)
      (commonWeylMeasure V) :=
    (((continuous_apply j).comp ((continuous_apply i).comp hc)).pow 2).integrableOn_Icc
  have hsum : (∫ E in Icc (-R) R,
      (GeneralTransfer.transfer V E x 0 0)^2+(GeneralTransfer.transfer V E x 0 1)^2+
      (GeneralTransfer.transfer V E x 1 0)^2+(GeneralTransfer.transfer V E x 1 1)^2
        ∂commonWeylMeasure V) ≤ 4*continuumEntryMomentBound V R := by
    have hI4 := integral_add (((he 0 0).add (he 0 1)).add (he 1 0)) (he 1 1)
    have hI3 := integral_add ((he 0 0).add (he 0 1)) (he 1 0)
    have hI2 := integral_add (he 0 0) (he 0 1)
    dsimp only [Pi.add_apply] at hI4 hI3 hI2
    linarith [hI4,hI3,hI2,general_commonWeylMeasure_continuum_entry_moment V R hR x hx 0 0,
      general_commonWeylMeasure_continuum_entry_moment V R hR x hx 0 1,
      general_commonWeylMeasure_continuum_entry_moment V R hR x hx 1 0,
      general_commonWeylMeasure_continuum_entry_moment V R hR x hx 1 1]
  apply (integral_mono (general_commonWeylMeasure_transfer_integrable V R x hx)
    (((he 0 0).add (he 0 1)).add (he 1 0) |>.add (he 1 1))
    (fun E => matrix_opNorm_sq_le_entries (GeneralTransfer.transfer V E x))).trans
  exact hsum.trans (by unfold continuumMomentBound; linarith)
end ACInstability.Spectral
