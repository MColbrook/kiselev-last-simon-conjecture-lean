/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.Continuum

/-! The exact Mathlib-only Challenge certificate for the genuine periodic
whole-line Schrödinger graph, at every real energy and every band edge. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Topology InnerProductSpace LinearPMap
namespace ACInstability.Submission
open Floquet Floquet.WholeLine

theorem periodicWholePotential_eq_actual (l : ℝ) (q : ℕ) :
    Palomar.periodicWholePotential l q=(fun x => boundedContinuumPeriodicPotential q l x) := rfl

theorem continuumMonodromy_eq_actual (l : ℝ) (q : ℕ) (E : ℝ) :
    Palomar.continuumMonodromy l q E=continuumMonodromy q l E := rfl

theorem periodic_continuum_floquet_certificate (l : ℝ) (q : ℕ) (hq : 2≤q) :
    Palomar.FloquetSpectrum (Palomar.wholeSchrodingerGraph (Palomar.periodicWholePotential l q))
      (fun E => Palomar.halfTrace (Palomar.continuumMonodromy l q E)) := by
  change Palomar.FloquetSpectrum
    (Palomar.wholeSchrodingerGraph (fun x => boundedContinuumPeriodicPotential q l x))
    (continuumHalfTrace q l)
  exact ⟨wholeSchrodingerGraph_isSelfAdjoint (boundedContinuumPeriodicPotential q l),
    whole_periodic_continuum_spectralPoint_iff q hq l,
    whole_periodic_continuum_gap_components q hq l⟩
end ACInstability.Submission
