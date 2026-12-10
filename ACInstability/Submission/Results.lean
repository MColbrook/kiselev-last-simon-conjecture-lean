module
public import ACInstability.Submission.Analytic
public import ACInstability.Submission.DiscreteGraph
public import ACInstability.Submission.ContinuumGraph
public import ACInstability.Submission.BoundedCertificates
public import ACInstability.DiscreteResults
public import ACInstability.ContinuumResults

/-! Full spectral conclusions in the literal, Mathlib-only Challenge
interface, with actual graph and resolvent data supplied as proofs. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction LinearPMap
namespace ACInstability.Submission
open ACInstability.Spectral ACInstability.Continuum

theorem ae_membership_empty_of_null (S : Set ℝ) (hS : volume S=0) :
    ∀ᵐ E : ℝ ∂volume, E∈S ↔ E∈(∅:Set ℝ) := by
  have hn : ∀ᵐ E : ℝ ∂volume, E∉S := by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using hS
  filter_upwards [hn] with E he
  simpa only [mem_empty_iff_false] using iff_false_intro he

theorem discrete_hasACSupport_of_ae (v : ℕ→ᵇℝ) (β : Option ℝ) (S : Set ℝ)
    (hS : ∀ᵐ E : ℝ ∂volume,
      E∈Discrete.boundaryACSupport v (Palomar.discreteBoundaryOfOption β) ↔ E∈S) :
    Palomar.HasACSupport (Palomar.jacobiGraph (v:ℕ→ℝ) β) S := by
  exact bounded_hasACSupport_of_vector
    (Discrete.boundaryJacobi v (Palomar.discreteBoundaryOfOption β))
    (Discrete.boundaryJacobi_selfAdjoint v (Palomar.discreteBoundaryOfOption β)) (Discrete.delta 0)
    (Discrete.boundaryMeasure_maximal v (Palomar.discreteBoundaryOfOption β))
    (Palomar.jacobiGraph (v:ℕ→ℝ) β) (Palomar.jacobiGraph_actual v β) S hS

theorem continuum_hasACSupport_of_ae (V : BoundedRealPotential) (β : Option ℝ) (S : Set ℝ)
    (hS : ∀ᵐ E : ℝ ∂volume,
      E∈schrodingerACSupport (continuumBoundary β) V ↔ E∈S) :
    Palomar.HasACSupport (Palomar.schrodingerGraph (fun x => V x) β) S := by
  let C := cayleyRealization (schrodinger_isSelfAdjoint (continuumBoundary β) V)
  apply unbounded_hasACSupport C
    (schrodinger_isSelfAdjoint (continuumBoundary β) V).dense_domain
    (schrodinger_isSelfAdjoint (continuumBoundary β) V)
    (Palomar.schrodingerGraph (fun x => V x) β) (schrodingerGraph_iff V β) S
  exact hS

theorem spectral_actual : Palomar.SpectralWitness backgroundSite perturbationSite
    continuumBackground continuumPerturbation := by
  constructor
  · intro β
    refine ⟨?_,?_,?_⟩
    · exact discrete_hasACSupport_of_ae boundedBackground β (Ioo (-2:ℝ) 2)
        (discrete_background_ac_all_boundaries (Palomar.discreteBoundaryOfOption β))
    · have h := discrete_hasACSupport_of_ae (boundedBackground+boundedPerturbation) β ∅
        (ae_membership_empty_of_null _
          (discrete_perturbed_no_ac_all_boundaries (Palomar.discreteBoundaryOfOption β)))
      exact h
    · intro J
      have h := discrete_hasACSupport_of_ae (boundedBackground+boundedCappedPerturbation J) β ∅
        (ae_membership_empty_of_null _
          (discrete_capped_no_ac_all_boundaries J (Palomar.discreteBoundaryOfOption β)))
      have he : ((boundedBackground+boundedCappedPerturbation J : ℕ→ᵇℝ):ℕ→ℝ)=
          (fun n => backgroundSite n+cappedPerturbationSite J n) := by funext n; rfl
      rw [he] at h
      simpa only [Palomar.capNat_actual] using h
  · intro β
    refine ⟨?_,?_,?_⟩
    · exact continuum_hasACSupport_of_ae boundedContinuumBackground β (Ioi (0:ℝ))
        (continuum_background_ac_all_boundaries (continuumBoundary β))
    · exact continuum_hasACSupport_of_ae boundedContinuumPerturbed β ∅
        (ae_membership_empty_of_null _
          (continuum_perturbed_no_ac_all_boundaries (continuumBoundary β)))
    · intro J
      have h := continuum_hasACSupport_of_ae (boundedCappedContinuumPerturbed J) β ∅
        (ae_membership_empty_of_null _
          (continuum_capped_no_ac_all_boundaries J (continuumBoundary β)))
      have he : (fun x => boundedCappedContinuumPerturbed J x)=
          (fun x => continuumBackground x+cappedContinuumPerturbation J x) := by funext x; rfl
      rw [he] at h
      simpa only [Palomar.capHalfLine_actual] using h
end ACInstability.Submission
