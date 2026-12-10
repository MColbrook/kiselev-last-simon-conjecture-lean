/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Submission.Results
public import ACInstability.Submission.EssentialCertificates
public import ACInstability.Essential.Continuum

/-! Actual essential-spectrum conclusions in the literal graph interface.
All six constructed families use the same potentials as the main theorem. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped BoundedContinuousFunction LinearPMap

namespace ACInstability.Submission
open ACInstability.Continuum ACInstability.Essential

theorem discreteSpectrumOutside_of_hasEssentialSpectrum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : H→H→Prop) (S : Set ℝ) (hS : IsClosed S)
    (h : Palomar.HasEssentialSpectrum G S) : Palomar.DiscreteSpectrumOutside G S := by
  obtain ⟨A,_hd,hA,hG⟩ := h.1
  have heq : essSpectrum (A:=A) hA=S := by
    ext E
    exact (unbounded_singularSequence_iff_graph A hA G hG E).trans (h.2 E)
  exact discreteSpectrumOutside_of_ess_eq A hA G hG S hS heq

theorem discrete_hasEssentialSpectrum_of_decay (v : ℕ→ᵇℝ)
    (hv : Tendsto (v:ℕ→ℝ) atTop (nhds 0)) (β : Option ℝ) :
    Palomar.HasEssentialSpectrum (Palomar.jacobiGraph (v:ℕ→ℝ) β)
      (Icc (-((2:ℕ):ℝ)) ((2:ℕ):ℝ)) := by
  refine ⟨bounded_isSelfAdjointGraph
    (Discrete.boundaryJacobi v (Palomar.discreteBoundaryOfOption β))
    (Discrete.boundaryJacobi_selfAdjoint v (Palomar.discreteBoundaryOfOption β))
    _ (Palomar.jacobiGraph_actual v β),?_⟩
  intro E
  exact jacobiGraph_singularSequence_iff v hv β E

theorem continuum_hasEssentialSpectrum_of_decay (V : BoundedRealPotential)
    (hV : Tendsto (fun x : ℝ => V x) atTop (nhds 0)) (β : Option ℝ) :
    Palomar.HasEssentialSpectrum (Palomar.schrodingerGraph (fun x => V x) β)
      (Ici (0:ℝ)) := by
  refine ⟨schrodinger_isSelfAdjointGraph V β,?_⟩
  intro E
  change (∃ u f : ℕ→HalfLineL2, (∀ n, Palomar.schrodingerGraph (fun x => V x) β (u n) (f n)) ∧
    Tendsto (fun n => ‖u n‖) atTop (nhds 1) ∧
    (∀ g : HalfLineL2, Tendsto (fun n => inner ℂ g (u n)) atTop (nhds 0)) ∧
    Tendsto (fun n => ‖f n-(E:ℂ) • u n‖) atTop (nhds 0)) ↔ _
  rw [← unbounded_singularSequence_iff_graph
    (schrodinger (continuumBoundary β) V) (schrodinger_isSelfAdjoint (continuumBoundary β) V)
    (Palomar.schrodingerGraph (fun x => V x) β) (schrodingerGraph_iff V β) E]
  rw [continuum_essential_spectrum_of_decay V hV (continuumBoundary β)]

theorem essential_sets_actual : Palomar.EssentialWitness backgroundSite perturbationSite
    continuumBackground continuumPerturbation := by
  constructor
  · intro β
    refine ⟨?_,?_,?_⟩
    · exact discrete_hasEssentialSpectrum_of_decay boundedBackground backgroundSite_tendsto_zero β
    · have ht := backgroundSite_tendsto_zero.add perturbationSite_tendsto_zero
      simp only [zero_add] at ht
      exact discrete_hasEssentialSpectrum_of_decay (boundedBackground+boundedPerturbation) ht β
    · intro J
      have ht := backgroundSite_tendsto_zero.add (cappedPerturbationSite_tendsto_zero J)
      simp only [zero_add] at ht
      have h := discrete_hasEssentialSpectrum_of_decay
        (boundedBackground+boundedCappedPerturbation J) ht β
      have he : ((boundedBackground+boundedCappedPerturbation J:ℕ→ᵇℝ):ℕ→ℝ)=
          (fun n => backgroundSite n+cappedPerturbationSite J n) := by funext n; rfl
      rw [he] at h
      simpa only [Palomar.capNat_actual] using h
  · intro β
    refine ⟨?_,?_,?_⟩
    · exact continuum_hasEssentialSpectrum_of_decay boundedContinuumBackground
        continuumBackground_tendsto_zero β
    · have ht := continuumBackground_tendsto_zero.add continuumPerturbation_tendsto_zero
      simp only [zero_add] at ht
      exact continuum_hasEssentialSpectrum_of_decay boundedContinuumPerturbed ht β
    · intro J
      have ht := continuumBackground_tendsto_zero.add (cappedContinuumPerturbation_tendsto_zero J)
      simp only [zero_add] at ht
      have h := continuum_hasEssentialSpectrum_of_decay (boundedCappedContinuumPerturbed J) ht β
      have he : (fun x => boundedCappedContinuumPerturbed J x)=
          (fun x => continuumBackground x+cappedContinuumPerturbation J x) := by funext x; rfl
      rw [he] at h
      simpa only [Palomar.capHalfLine_actual] using h

theorem discrete_spectrum_actual : Palomar.DiscreteSpectrumWitness
    backgroundSite perturbationSite continuumBackground continuumPerturbation := by
  have h := essential_sets_actual
  constructor
  · intro β
    refine ⟨?_,?_,?_⟩
    · exact discreteSpectrumOutside_of_hasEssentialSpectrum _ _ isClosed_Icc (h.1 β).1
    · exact discreteSpectrumOutside_of_hasEssentialSpectrum _ _ isClosed_Icc (h.1 β).2.1
    · intro J
      exact discreteSpectrumOutside_of_hasEssentialSpectrum _ _ isClosed_Icc ((h.1 β).2.2 J)
  · intro β
    refine ⟨?_,?_,?_⟩
    · exact discreteSpectrumOutside_of_hasEssentialSpectrum _ _ isClosed_Ici (h.2 β).1
    · exact discreteSpectrumOutside_of_hasEssentialSpectrum _ _ isClosed_Ici (h.2 β).2.1
    · intro J
      exact discreteSpectrumOutside_of_hasEssentialSpectrum _ _ isClosed_Ici ((h.2 β).2.2 J)
end ACInstability.Submission
