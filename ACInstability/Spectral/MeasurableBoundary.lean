/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Spectral.MeasurableCyclicity
public import ACInstability.Spectral.ContinuumBoundaryDensity

/-! Actual AC support and common-measure null sets for every bounded
measurable potential and every fixed self-adjoint left boundary. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
namespace ACInstability.Continuum

theorem ae_schrodingerACSupport_eq_dirichlet_measurable
    (V : BoundedRealPotential) (boundary : LeftBoundary) :
    ∀ᵐ E : ℝ ∂volume,
      E∈schrodingerACSupport boundary V ↔ E∈schrodingerACSupport .dirichlet V := by
  cases boundary with
  | dirichlet => exact Eventually.of_forall (fun _ => Iff.rfl)
  | robin b =>
      filter_upwards [ae_schrodingerACSupport_iff_weylVectorMeasure_measurable V,
        ae_schrodingerACSupport_iff_robinWeylVectorMeasure_measurable V b,
        ae_weylVectorMeasure_density_robin V b] with E hD hR hDR
      exact hR.trans (hDR.symm.trans hD.symm)

theorem commonWeylDensity_pos_iff_acSupport_measurable
    (V : BoundedRealPotential) :
    ∀ᵐ E : ℝ ∂volume,
      0<commonWeylDensity V E ↔ E∈schrodingerACSupport .dirichlet V := by
  filter_upwards [ae_schrodingerACSupport_iff_weylVectorMeasure_measurable V,
    ae_weylVectorMeasure_density_robin V 0] with E hD hDR
  change 0<min ((weylVectorMeasure V).rnDeriv volume E)
    ((robinWeylVectorMeasure V 0).rnDeriv volume E) ↔ _
  rw [lt_min_iff]
  exact ⟨fun h => hD.mpr h.1,fun h => ⟨hD.mp h,hDR.mp (hD.mp h)⟩⟩

theorem commonWeylMeasure_null_iff_acSupport_measurable
    (V : BoundedRealPotential) (S : Set ℝ) :
    commonWeylMeasure V S=0 ↔ volume (S∩schrodingerACSupport .dirichlet V)=0 := by
  rw [commonWeylMeasure_null_iff]
  have heq : S∩{E | 0<(weylVectorMeasure V).rnDeriv volume E} =ᵐ[volume]
      S∩schrodingerACSupport .dirichlet V := by
    filter_upwards [ae_schrodingerACSupport_iff_weylVectorMeasure_measurable V] with E he
    exact propext (and_congr Iff.rfl he.symm)
  rw [measure_congr heq]
end ACInstability.Continuum
