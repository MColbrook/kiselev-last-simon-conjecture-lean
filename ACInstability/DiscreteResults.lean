module
public import ACInstability.Spectral.FreeBand
public import ACInstability.Spectral.DiscreteDestruction
public import ACInstability.Spectral.BoundedTransferAC
public import ACInstability.Operators.DiscreteBoundary

/-! The spectral conclusions of Theorem 1.1 and the capped refinement for the
actual discrete potentials, using genuine maximal scalar spectral measures.
Coordinate n here is the source's positive site n+1. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open ACInstability.Spectral ACInstability.Discrete
open scoped BoundedContinuousFunction
namespace ACInstability

theorem ae_background_discreteACSupport_eq :
    ∀ᵐ E : ℝ ∂volume,
      E∈discreteACSupport boundedBackground ↔ E∈Ioo (-2:ℝ) 2 := by
  filter_upwards [ae_background_mem_discreteACSupport,
    ae_discreteACSupport_in_freeBand boundedBackground backgroundSite_tendsto_zero] with E hi ho
  exact ⟨ho,hi⟩

theorem perturbed_discreteACSupport_null :
    volume (discreteACSupport (boundedBackground+boundedPerturbation))=0 := by
  have hv : Tendsto (boundedBackground+boundedPerturbation : ℕ →ᵇ ℝ) atTop (nhds 0) := by
    have ht := backgroundSite_tendsto_zero.add perturbationSite_tendsto_zero
    simp only [zero_add] at ht
    exact ht.congr' (Filter.Eventually.of_forall (fun n => rfl))
  have ha : ∀ᵐ E ∂volume, E∉Ioo (-2:ℝ) 2∩discreteACSupport (boundedBackground+boundedPerturbation) := by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using perturbed_discreteACSupport_freeBand_null
  have hno : ∀ᵐ E ∂volume, E∉discreteACSupport (boundedBackground+boundedPerturbation) := by
    filter_upwards [ha,ae_discreteACSupport_in_freeBand _ hv] with E ha hb hE
    exact ha ⟨hb hE,hE⟩
  simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hno

theorem cappedPerturbationSite_tendsto_zero (J : ℕ) :
    Tendsto (cappedPerturbationSite J) atTop (nhds 0) := by
  apply perturbationSite_tendsto_zero.congr'
  filter_upwards [eventually_ge_atTop (blockStart J)] with n hn
  exact (cappedPerturbationSite_eq_on_tail J n hn).symm

theorem capped_discreteACSupport_null (J : ℕ) :
    volume (discreteACSupport (boundedBackground+boundedCappedPerturbation J))=0 := by
  have hv : Tendsto (boundedBackground+boundedCappedPerturbation J : ℕ →ᵇ ℝ) atTop (nhds 0) := by
    have ht := backgroundSite_tendsto_zero.add (cappedPerturbationSite_tendsto_zero J)
    simp only [zero_add] at ht
    exact ht.congr' (Filter.Eventually.of_forall (fun n => rfl))
  have ha : ∀ᵐ E ∂volume, E∉Ioo (-2:ℝ) 2∩discreteACSupport (boundedBackground+boundedCappedPerturbation J) := by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using capped_discreteACSupport_freeBand_null J
  have hno : ∀ᵐ E ∂volume, E∉discreteACSupport (boundedBackground+boundedCappedPerturbation J) := by
    filter_upwards [ha,ae_discreteACSupport_in_freeBand _ hv] with E ha hb hE
    exact ha ⟨hb hE,hE⟩
  simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hno

theorem discrete_background_ac_all_boundaries (β : LeftBoundary) :
    ∀ᵐ E : ℝ ∂volume,
      E∈boundaryACSupport boundedBackground β ↔ E∈Ioo (-2:ℝ) 2 := by
  filter_upwards [ae_boundaryACSupport_eq boundedBackground β,
    ae_background_discreteACSupport_eq] with E hb he
  exact hb.trans he

theorem discrete_perturbed_no_ac_all_boundaries (β : LeftBoundary) :
    volume (boundaryACSupport (boundedBackground+boundedPerturbation) β)=0 := by
  have he : boundaryACSupport (boundedBackground+boundedPerturbation) β =ᵐ[volume]
      discreteACSupport (boundedBackground+boundedPerturbation) := by
    filter_upwards [ae_boundaryACSupport_eq (boundedBackground+boundedPerturbation) β] with E hE
    exact propext hE
  exact (measure_congr he).trans perturbed_discreteACSupport_null

theorem discrete_capped_no_ac_all_boundaries (J : ℕ) (β : LeftBoundary) :
    volume (boundaryACSupport (boundedBackground+boundedCappedPerturbation J) β)=0 := by
  have he : boundaryACSupport (boundedBackground+boundedCappedPerturbation J) β =ᵐ[volume]
      discreteACSupport (boundedBackground+boundedCappedPerturbation J) := by
    filter_upwards [ae_boundaryACSupport_eq (boundedBackground+boundedCappedPerturbation J) β] with E hE
    exact propext hE
  exact (measure_congr he).trans (capped_discreteACSupport_null J)
end ACInstability
