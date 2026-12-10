/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Spectral.MeasurableMEstimate
public import ACInstability.Spectral.ContinuumBoundedAC

/-! Full bounded-transfer implication for arbitrary bounded measurable
continuum potentials. The support is that of the actual self-adjoint operator
PVM, and every fixed Dirichlet or Robin boundary is covered. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology
namespace ACInstability.Spectral
open ACInstability.Continuum ACInstability.Transfer

theorem ae_weyl_density_pos_of_bounded_general_transfer (V : BoundedRealPotential) :
    ∀ᵐ E : ℝ ∂volume,
      (∃ C : ℝ,∀ x : ℝ,0≤x → euclideanOpNorm (GeneralTransfer.transfer V E x)≤C) →
      0<(weylVectorMeasure V).rnDeriv volume E := by
  filter_upwards [ae_weyl_density_pos_of_im_lower V] with E hread hbound
  obtain ⟨C,hC⟩ := hbound
  have hCpos : 0 < |C|+1 := by positivity
  have hb (x : ℝ) (hx : 0≤x) :
      euclideanOpNorm (GeneralTransfer.transfer V E x)≤|C|+1 :=
    (hC x hx).trans (by linarith [le_abs_self C])
  exact hread (general_bounded_transfer_weyl_im_lower V E (|C|+1) hCpos hb)

theorem ae_bounded_general_transfer_mem_acSupport
    (V : BoundedRealPotential) (boundary : LeftBoundary) :
    ∀ᵐ E : ℝ ∂volume,
      (∃ C : ℝ,∀ x : ℝ,0≤x → euclideanOpNorm (GeneralTransfer.transfer V E x)≤C) →
      E∈schrodingerACSupport boundary V := by
  cases boundary with
  | dirichlet =>
    filter_upwards [ae_weyl_density_pos_of_bounded_general_transfer V,
      ae_weyl_density_mem_schrodingerACSupport V] with E hd hs hbound
    exact hs (hd hbound)
  | robin b =>
    filter_upwards [ae_weyl_density_pos_of_bounded_general_transfer V,
      ae_weylVectorMeasure_density_robin V b,
      ae_robinWeyl_density_mem_schrodingerACSupport V b] with E hd he hs hbound
    exact hs (he.mp (hd hbound))

/-- Source Lemma2.1, for every bounded measurable real potential and every
fixed left boundary. No measurability assumption on B is needed for this
stronger set-theoretic version of the Lebesgue-null conclusion. -/
theorem lemma_2_1_continuum_pointwise (V : BoundedRealPotential) (B : Set ℝ)
    (hB : ∀ E∈B,∃ C : ℝ,∀ x : ℝ,0≤x →
      euclideanOpNorm (GeneralTransfer.transfer V E x)≤C)
    (boundary : LeftBoundary) : volume (B\schrodingerACSupport boundary V)=0 := by
  have hAE := ae_bounded_general_transfer_mem_acSupport V boundary
  apply measure_mono_null _ (ae_iff.mp hAE)
  intro E hE hImp
  exact hE.2 (hImp (hB E hE.1))

/-- The literal a.e. hypothesis of source Lemma2.1. -/
theorem lemma_2_1_continuum (V : BoundedRealPotential) (B : Set ℝ)
    (hB : ∀ᵐ E : ℝ ∂volume,E∈B → ∃ C : ℝ,∀ x : ℝ,0≤x →
      euclideanOpNorm (GeneralTransfer.transfer V E x)≤C)
    (boundary : LeftBoundary) : volume (B\schrodingerACSupport boundary V)=0 := by
  have h : ∀ᵐ E : ℝ ∂volume,E∈B → E∈schrodingerACSupport boundary V := by
    filter_upwards [ae_bounded_general_transfer_mem_acSupport V boundary,hB]
      with E hAC hbounded hEB
    exact hAC (hbounded hEB)
  apply measure_mono_null _ (ae_iff.mp h)
  intro E hE hImp
  exact hE.2 (hImp hE.1)
end ACInstability.Spectral
