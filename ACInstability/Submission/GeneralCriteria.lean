/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Submission.Results
public import ACInstability.Spectral.GeneralBoundedTransferAC
public import ACInstability.Spectral.GeneralSpectralCriteria
public import ACInstability.Continuum.GeneralTransferIntegral

/-! Full general continuum spectral criteria in the independently reviewed
Mathlib-only statement interface. The actual fundamental, PVM supports and
moment measures are constructed by the imported kernel-checked proofs. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace ACInstability.Submission
open ACInstability.Continuum ACInstability.Spectral ACInstability.Transfer

theorem general_fundamental_actual (V : BoundedRealPotential) :
    Palomar.IsFundamentalTransfer (fun x => V x) (GeneralTransfer.transfer V) := by
  constructor
  · intro E
    refine ⟨GeneralTransfer.algebraTransfer_zero V E,
      GeneralTransfer.algebraTransfer_continuousOn V E,GeneralTransfer.transfer_det V E,?_⟩
    intro x hx j
    constructor
    · simpa [GeneralTransfer.transfer,Matrix.one_apply] using
        GeneralTransfer.algebraTransfer_entry_integral_eq_explicit V E x hx 0 j
    · simpa [GeneralTransfer.transfer,Matrix.one_apply] using
        GeneralTransfer.algebraTransfer_entry_integral_eq_explicit V E x hx 1 j
  · exact general_transfer_energy_continuous V

theorem general_boundedTransferToAC_actual (V : BoundedRealPotential) :
    Palomar.BoundedTransferToAC (GeneralTransfer.transfer V) (schrodingerACSupport .dirichlet V) := by
  intro B _hBm hB
  apply lemma_2_1_continuum V B _ .dirichlet
  simpa only [Palomar.euclideanMatrixNorm,euclideanOpNorm_eq] using hB

theorem general_compactTransferMoments_actual (V : BoundedRealPotential) :
    Palomar.CompactTransferMoments (GeneralTransfer.transfer V) (schrodingerACSupport .dirichlet V) := by
  intro a b
  obtain ⟨ν,h,C,hfin,hmeas,hint,hNonneg,hEq,hZero,hSupport,hC,hMom⟩ :=
    lemma_2_2_continuum V a b
  refine ⟨ν,h,C,hfin,hmeas,hint,hNonneg,hEq,hZero,hSupport .dirichlet,hC,?_⟩
  simpa only [Palomar.euclideanMatrixNorm] using hMom

theorem general_endpointGrowthExclusion_actual (V : BoundedRealPotential) :
    Palomar.EndpointGrowthExclusion (GeneralTransfer.transfer V) (schrodingerACSupport .dirichlet V) := by
  intro a b m M x hn ho hp hrel hg
  apply proposition_2_3_continuum V a b m M x hn ho hp _ hg .dirichlet
  simpa only [Palomar.euclideanMatrixNorm] using hrel

theorem general_continuum_criteria_actual (V : BoundedRealPotential) :
    Palomar.GeneralContinuumCriteria (fun x => V x) := by
  refine ⟨GeneralTransfer.transfer V,schrodingerACSupport .dirichlet V,
    general_fundamental_actual V,schrodingerACSupport_measurable .dirichlet V,?_,
    general_boundedTransferToAC_actual V,general_compactTransferMoments_actual V,
    general_endpointGrowthExclusion_actual V⟩
  intro β
  exact continuum_hasACSupport_of_ae V β (schrodingerACSupport .dirichlet V)
    (ae_schrodingerACSupport_eq_dirichlet_measurable V (continuumBoundary β))

theorem general_continuum_criteria_of_bounded (V : ℝ→ℝ)
    (hV : Palomar.BoundedHalfLinePotential V) : Palomar.GeneralContinuumCriteria V := by
  obtain ⟨hmeas,B,hB⟩ := hV
  let U : BoundedRealPotential :=
    { toFun := V
      measurable := hmeas
      bound := ⟨|B|,abs_nonneg B⟩
      abs_le := fun x hx => (hB x hx).trans (le_abs_self B) }
  exact general_continuum_criteria_actual U
end ACInstability.Submission
