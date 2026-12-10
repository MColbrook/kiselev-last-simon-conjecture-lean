/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.ContinuumBand
public import ACInstability.Floquet.ContinuumGap
public import ACInstability.Submission.WholeLineGraph
public import Mathlib.Topology.Connected.Basic

/-! Full ordinary spectrum of the actual infinite periodic square-barrier
Schrödinger operator. Its whole-line weak-H² differential realization is
self-adjoint, and the spectrum means failure of a bounded two-sided inverse.
Both directions include every real energy and both threshold energies. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap
namespace ACInstability.Floquet
open WholeLine

def wholeContinuumRealSpectrum (q : ℕ) (l : ℝ) : Set ℝ :=
  {E | (E:ℂ)∈Continuum.pmapSpectrum (schrodinger (boundedContinuumPeriodicPotential q l))}

theorem whole_periodic_continuum_spectrum_iff (q : ℕ) (hq : 2≤q) (l E : ℝ) :
    (E:ℂ)∈Continuum.pmapSpectrum (schrodinger (boundedContinuumPeriodicPotential q l)) ↔
      |continuumHalfTrace q l E|≤1 := by
  constructor
  · intro hspec
    by_contra hn
    exact not_mem_schrodingerSpectrum_of_hyperbolic q hq l E (lt_of_not_ge hn) hspec
  · exact mem_schrodingerSpectrum_of_band q hq l E

theorem whole_periodic_continuum_spectrum (q : ℕ) (hq : 2≤q) (l : ℝ) :
    wholeContinuumRealSpectrum q l={E | |continuumHalfTrace q l E|≤1} := by
  ext E
  exact whole_periodic_continuum_spectrum_iff q hq l E

theorem whole_periodic_continuum_spectralPoint_iff (q : ℕ) (hq : 2≤q) (l E : ℝ) :
    Palomar.IsRealSpectralPoint
      (Palomar.wholeSchrodingerGraph (fun x => boundedContinuumPeriodicPotential q l x)) E ↔
      |continuumHalfTrace q l E|≤1 := by
  rw [Submission.wholeSchrodingerGraph_spectralPoint_iff]
  exact whole_periodic_continuum_spectrum_iff q hq l E

theorem whole_periodic_continuum_gap_components (q : ℕ) (hq : 2≤q) (l E : ℝ) :
    connectedComponentIn {t | ¬ Palomar.IsRealSpectralPoint
      (Palomar.wholeSchrodingerGraph (fun x => boundedContinuumPeriodicPotential q l x)) t} E=
      connectedComponentIn {t | 1 < |continuumHalfTrace q l t|} E := by
  have hset : {t | ¬ Palomar.IsRealSpectralPoint
      (Palomar.wholeSchrodingerGraph (fun x => boundedContinuumPeriodicPotential q l x)) t}=
      {t | 1 < |continuumHalfTrace q l t|} := by
    ext t
    simp only [mem_setOf_eq,whole_periodic_continuum_spectralPoint_iff q hq l t,not_le]
  rw [hset]
end ACInstability.Floquet
