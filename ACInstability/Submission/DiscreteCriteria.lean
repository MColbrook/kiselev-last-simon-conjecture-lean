module
public import ACInstability.Submission.Results
public import ACInstability.Spectral.DiscreteSpectralCriteria
public import ACInstability.Spectral.BoundedTransferAC

/-! Genuine general lattice criteria in the literal spectral graph interface.
The transfer is the actual normalized Jacobi recurrence. The finite moment
measure is chosen once before all natural spatial endpoints. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction Matrix.Norms.L2Operator
namespace ACInstability.Submission
open ACInstability.Spectral ACInstability.Transfer

theorem discrete_common_support_graph (v : ℕ →ᵇ ℝ) (β : Option ℝ) :
    Palomar.HasACSupport (Palomar.jacobiGraph (v : ℕ → ℝ) β) (discreteACSupport v) :=
  discrete_hasACSupport_of_ae v β (discreteACSupport v)
    (Discrete.ae_boundaryACSupport_eq v (Palomar.discreteBoundaryOfOption β))

theorem discrete_bounded_transfer_to_ac (v : ℕ →ᵇ ℝ) (B : Set ℝ)
    (_hB : MeasurableSet B)
    (hb : ∀ᵐ E : ℝ ∂volume,E∈B → ∃ C : ℝ,∀ n : ℕ,‖discreteTransfer v E n‖≤C) :
    volume (B\discreteACSupport v)=0 := by
  have hAE : ∀ᵐ E : ℝ ∂volume,E∈B → E∈discreteACSupport v := by
    filter_upwards [hb,ae_bounded_transfer_mem_discreteACSupport v] with E hbound hac hEB
    obtain ⟨C,hC⟩ := hbound hEB
    apply hac
    refine ⟨|C|+1,by positivity,?_⟩
    intro n
    exact (hC n).trans ((le_abs_self C).trans (by linarith))
  have hset : B\discreteACSupport v={E : ℝ | ¬ (E∈B → E∈discreteACSupport v)} := by
    ext E
    simp only [Set.mem_sdiff,Set.mem_ofPred_eq,not_imp]
  rw [hset]
  exact ae_iff.mp hAE

theorem discrete_compact_moments_common_support (v : ℕ →ᵇ ℝ) (a b : ℝ) :
    ∃ (ν : Measure ℝ) (h : ℝ → ℝ) (C : ℝ),
      IsFiniteMeasure ν ∧ Measurable h ∧ Integrable h volume ∧ (∀ E,0≤h E) ∧
      ν=volume.withDensity (fun E => ENNReal.ofReal (h E)) ∧
      (∀ E,E∉Icc a b → h E=0) ∧
      (∀ᵐ E : ℝ ∂volume,0<h E ↔ E∈Icc a b ∧ E∈discreteACSupport v) ∧
      0<C ∧ ∀ n : ℕ,Integrable (fun E => ‖discreteTransfer v E n‖^2) ν ∧
        (∫ E,‖discreteTransfer v E n‖^2 ∂ν)≤C := by
  obtain ⟨ν,h,C,hν,hm,hi,hn,heq,hs,hpos,hC,hbound⟩ := lemma_2_2_discrete v a b
  refine ⟨ν,h,C,hν,hm,hi,hn,heq,hs,?_,hC,hbound⟩
  filter_upwards [hpos (.robin 0),Discrete.ae_boundaryACSupport_eq v (.robin 0)]
    with E hp hb
  exact hp.trans (and_congr Iff.rfl hb)

theorem discrete_endpoint_growth_common_support (v : ℕ →ᵇ ℝ) (a b : ℝ)
    (m : ℕ → ℕ) (M : ℕ → ℝ) (x : ℕ → ℕ → ℕ)
    (ordered : ∀ j,StrictMonoOn (x j) (Iic (m j))) (positive : ∀ j,0<M j)
    (relativeGrowth : ∀ j,∀ E∈Icc a b,∃ s,s<m j ∧
      M j≤‖discreteTransfer v E (x j (s+1))*(discreteTransfer v E (x j s))⁻¹‖)
    (growth : Tendsto (fun j => M j/((m j : ℝ)+1)) atTop atTop) :
    volume (Icc a b∩discreteACSupport v)=0 := by
  have h := proposition_2_3_discrete v a b m M x ordered positive relativeGrowth growth (.robin 0)
  have heq : Icc a b∩discreteACSupport v =ᵐ[volume]
      Icc a b∩Discrete.boundaryACSupport v (.robin 0) := by
    filter_upwards [Discrete.ae_boundaryACSupport_eq v (.robin 0)] with E hE
    exact propext (and_congr Iff.rfl hE.symm)
  exact (measure_congr heq).trans h

theorem discrete_fundamental_actual (v : ℕ →ᵇ ℝ) :
    Palomar.IsDiscreteFundamentalTransfer (v : ℕ → ℝ) (discreteTransfer v) := by
  constructor
  · intro E
    refine ⟨rfl,?_,discreteTransfer_det v E⟩
    intro n
    simp only [discreteTransfer,discreteTransferFrom,Nat.zero_add,ACInstability.discreteFree]
  · exact discreteTransfer_continuous v

theorem discrete_boundedTransferToAC_actual (v : ℕ →ᵇ ℝ) :
    Palomar.BoundedDiscreteTransferToAC (discreteTransfer v) (discreteACSupport v) := by
  intro B hBm hB
  apply discrete_bounded_transfer_to_ac v B hBm
  simpa only [Palomar.euclideanMatrixNorm] using hB

theorem discrete_compactTransferMoments_actual (v : ℕ →ᵇ ℝ) :
    Palomar.CompactDiscreteTransferMoments (discreteTransfer v) (discreteACSupport v) := by
  intro a b
  simpa only [Palomar.euclideanMatrixNorm] using discrete_compact_moments_common_support v a b

theorem discrete_endpointGrowthExclusion_actual (v : ℕ →ᵇ ℝ) :
    Palomar.DiscreteEndpointGrowthExclusion (discreteTransfer v) (discreteACSupport v) := by
  intro a b m M x ho hp hrel hg
  apply discrete_endpoint_growth_common_support v a b m M x ho hp _ hg
  simpa only [Palomar.euclideanMatrixNorm] using hrel

theorem general_discrete_criteria_actual (v : ℕ →ᵇ ℝ) :
    Palomar.GeneralDiscreteCriteria (v : ℕ → ℝ) := by
  exact ⟨discreteTransfer v,discreteACSupport v,discrete_fundamental_actual v,
    discreteACSupport_measurable v,discrete_common_support_graph v,
    discrete_boundedTransferToAC_actual v,discrete_compactTransferMoments_actual v,
    discrete_endpointGrowthExclusion_actual v⟩

theorem general_discrete_criteria_of_bounded (v : ℕ → ℝ)
    (hv : Palomar.BoundedLatticePotential v) : Palomar.GeneralDiscreteCriteria v := by
  obtain ⟨B,hB⟩ := hv
  let U : ℕ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete v |B|
    (fun n => by simpa only [Real.norm_eq_abs] using (hB n).trans (le_abs_self B))
  exact general_discrete_criteria_actual U

end ACInstability.Submission
