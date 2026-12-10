module
public import ACInstability.Spectral.ContinuumEndpointCriterion
public import ACInstability.Spectral.ContinuumTransferMoment
public import ACInstability.Spectral.ContinuumCyclicity
public import ACInstability.Spectral.PositiveDirichlet
public import ACInstability.Spectral.ContinuumBoundedAC
public import ACInstability.Potentials.ContinuumBounded

/-! Full continuum spectral conclusions for the paper's actual bounded
measurable potentials and actual self-adjoint Dirichlet/Robin operators.
AC supports are RN-density positivity sets of maximal scalar spectral
measures, compared modulo Lebesgue null sets. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator
open ACInstability.Spectral ACInstability.Continuum
namespace ACInstability

theorem ae_continuum_boundary_ac_eq_dirichlet
    (V : BoundedRealPotential) (v : ℕ→ℝ)
    (hV : ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1), V t=v n)
    (boundary : Continuum.LeftBoundary) :
    ∀ᵐ E : ℝ ∂volume,
      E∈schrodingerACSupport boundary V ↔ E∈schrodingerACSupport .dirichlet V := by
  cases boundary with
  | dirichlet => exact Filter.Eventually.of_forall (fun _ => Iff.rfl)
  | robin b =>
    filter_upwards [ae_schrodingerACSupport_iff_robinWeylVectorMeasure V b v hV,
      ae_schrodingerACSupport_iff_weylVectorMeasure V v hV,
      ae_weylVectorMeasure_density_robin V b] with E hr hd hm
    exact hr.trans (hm.symm.trans hd.symm)

theorem ae_nonnegative_continuumACSupport_positive
    (V : BoundedRealPotential) (v : ℕ→ℝ)
    (hV : ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1), V t=v n)
    (hpos : ∀ x, 0<x → 0≤V x) :
    ∀ᵐ E : ℝ ∂volume, E∈schrodingerACSupport .dirichlet V → 0<E := by
  have hnegative : commonWeylMeasure V (Iio (0:ℝ))=0 :=
    (commonWeylMeasure_le V).absolutelyContinuous
      (dirichlet_realPVM_negative_zero V hpos (weylCayley V) (weylSolution V Complex.I))
  have hdensity := (commonWeylMeasure_null_iff V (Iio (0:ℝ))).mp hnegative
  have hnot : ∀ᵐ E : ℝ ∂volume,
      E∉Iio (0:ℝ)∩{E | 0<(weylVectorMeasure V).rnDeriv volume E} := by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using hdensity
  filter_upwards [hnot,ae_schrodingerACSupport_iff_weylVectorMeasure V v hV,
    volume.ae_ne (0:ℝ)] with E hn he hne hE
  have hnonneg : 0≤E := le_of_not_gt (fun h => hn ⟨h,he.mp hE⟩)
  exact lt_of_le_of_ne hnonneg hne.symm

theorem continuum_commonWeyl_positive_null_of_tail_eq
    (V : BoundedRealPotential) (v : ℕ→ℝ)
    (hV : ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1), V t=v n)
    (N : ℕ) (htail : ∀ n, N≤n → v n=backgroundSite n+perturbationSite n) :
    commonWeylMeasure V (Ioi (0:ℝ))=0 := by
  apply measure_null_of_locally_null (Ioi (0:ℝ))
  intro E hE
  have hEpos : 0<E := hE
  let R := E+1
  have hR : 0≤R := by dsimp [R]; linarith
  let ν := (commonWeylMeasure V).restrict (Icc (-R) R)
  have hAC : ν≪(volume : Measure ℝ) := by
    have hdom : ν≤commonWeylMeasure V := Measure.restrict_le_self
    exact hdom.absolutelyContinuous.trans (commonWeylMeasure_absolutelyContinuous V)
  have hnull : ν (Ioi (0:ℝ))=0 :=
    continuum_moment_measure_positive_null_of_tail_eq v N htail ν hAC
      (continuumMomentBound V R)
      (fun n => commonWeylMeasure_continuum_transfer_integrable V v R n)
      (fun n => commonWeylMeasure_continuum_transfer_moment V v hV R hR n (Nat.cast_nonneg n))
  refine ⟨Ioi (0:ℝ)∩Icc (-R) R,?_,?_⟩
  · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (by dsimp [R]; linarith) (by dsimp [R]; linarith)))
  · simpa only [ν,Measure.restrict_apply measurableSet_Ioi] using hnull

theorem continuum_no_ac_of_nonnegative_tail_eq
    (V : BoundedRealPotential) (v : ℕ→ℝ)
    (hV : ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1), V t=v n)
    (hpos : ∀ x, 0<x → 0≤V x)
    (N : ℕ) (htail : ∀ n, N≤n → v n=backgroundSite n+perturbationSite n)
    (boundary : Continuum.LeftBoundary) : volume (schrodingerACSupport boundary V)=0 := by
  have hμ := continuum_commonWeyl_positive_null_of_tail_eq V v hV N htail
  have hd := (commonWeylMeasure_null_iff V (Ioi (0:ℝ))).mp hμ
  have hnot : ∀ᵐ E : ℝ ∂volume,
      E∉Ioi (0:ℝ)∩{E | 0<(weylVectorMeasure V).rnDeriv volume E} := by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using hd
  have hno : ∀ᵐ E : ℝ ∂volume, E∉schrodingerACSupport boundary V := by
    filter_upwards [hnot,ae_schrodingerACSupport_iff_weylVectorMeasure V v hV,
      ae_nonnegative_continuumACSupport_positive V v hV hpos,
      ae_continuum_boundary_ac_eq_dirichlet V v hV boundary] with E hn he hp hb hE
    have hD := hb.mp hE
    exact hn ⟨hp hD,he.mp hD⟩
  simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hno

theorem continuum_background_cell_shape :
    ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1), boundedContinuumBackground t=backgroundSite n := by
  intro n t ht
  change backgroundSite (Nat.floor t)=backgroundSite n
  rw [Nat.floor_eq_on_Ico n t ⟨ht.1.le,ht.2⟩]

theorem continuum_perturbed_cell_shape :
    ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1),
      boundedContinuumPerturbed t=backgroundSite n+perturbationSite n := by
  intro n t ht
  change backgroundSite (Nat.floor t)+perturbationSite (Nat.floor t)=_
  rw [Nat.floor_eq_on_Ico n t ⟨ht.1.le,ht.2⟩]

theorem continuum_capped_cell_shape (J : ℕ) :
    ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1),
      boundedCappedContinuumPerturbed J t=backgroundSite n+cappedPerturbationSite J n := by
  intro n t ht
  change backgroundSite (Nat.floor t)+cappedPerturbationSite J (Nat.floor t)=_
  rw [Nat.floor_eq_on_Ico n t ⟨ht.1.le,ht.2⟩]

theorem continuum_background_ac_all_boundaries (boundary : Continuum.LeftBoundary) :
    ∀ᵐ E : ℝ ∂volume,
      E∈schrodingerACSupport boundary boundedContinuumBackground ↔ E∈Ioi (0:ℝ) := by
  filter_upwards [ae_background_mem_continuumACSupport,
    ae_nonnegative_continuumACSupport_positive boundedContinuumBackground backgroundSite
      continuum_background_cell_shape (fun x _ => boundedContinuumBackground_nonneg x),
    ae_continuum_boundary_ac_eq_dirichlet boundedContinuumBackground backgroundSite
      continuum_background_cell_shape boundary] with E hi ho hb
  exact hb.trans ⟨ho,hi⟩

theorem continuum_perturbed_no_ac_all_boundaries (boundary : Continuum.LeftBoundary) :
    volume (schrodingerACSupport boundary boundedContinuumPerturbed)=0 :=
  continuum_no_ac_of_nonnegative_tail_eq boundedContinuumPerturbed
    (fun n => backgroundSite n+perturbationSite n) continuum_perturbed_cell_shape
    (fun x _ => boundedContinuumPerturbed_nonneg x) 0 (fun _ _ => rfl) boundary

theorem continuum_capped_no_ac_all_boundaries (J : ℕ) (boundary : Continuum.LeftBoundary) :
    volume (schrodingerACSupport boundary (boundedCappedContinuumPerturbed J))=0 := by
  apply continuum_no_ac_of_nonnegative_tail_eq (boundedCappedContinuumPerturbed J)
    (fun n => backgroundSite n+cappedPerturbationSite J n) (continuum_capped_cell_shape J)
    (fun x _ => boundedCappedContinuumPerturbed_nonneg J x) (blockStart J) _ boundary
  intro n hn
  rw [cappedPerturbationSite_eq_on_tail J n hn]
end ACInstability
