module
public import ACInstability.Spectral.ContinuumRobinWeyl
public import ACInstability.Spectral.RenormalizedBoundary
public import ACInstability.Spectral.ContinuumScalar

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal
namespace ACInstability.Continuum
open ACInstability.Spectral

/-- Actual finite vector spectral measures for Dirichlet and every fixed
Robin operator have the same AC-density support. Maximality of these
particular Weyl vectors is a separate assertion, not a premise here. -/
theorem ae_weylVectorMeasure_density_robin (V : BoundedRealPotential) (b : ℝ) :
    ∀ᵐ E : ℝ ∂volume,
      0 < (weylVectorMeasure V).rnDeriv volume E ↔
      0 < (robinWeylVectorMeasure V b).rnDeriv volume E := by
  apply ae_rnDeriv_pos_iff_of_reciprocal_representation
    (weylVectorMeasure V) (robinWeylVectorMeasure V b)
    (weylM V Complex.I).re (robinWeylM V b Complex.I).re b (weylM V) (robinWeylM V b)
  · intro z hz
    exact weylM_analyticAt V z (ne_of_gt hz)
  · intro z hz
    exact robinWeylM_analyticAt V b z (ne_of_gt hz)
  · exact weylM_im_pos V
  · exact robinWeylM_im_pos V b
  · intro z hz
    exact weylM_eq_renormalized V z (ne_of_gt hz)
  · intro z hz
    exact robinWeylM_eq_renormalized V b z (ne_of_gt hz)
  · intro z hz
    rfl

theorem ae_weyl_density_mem_schrodingerACSupport (V : BoundedRealPotential) :
    ∀ᵐ E : ℝ ∂volume, 0 < (weylVectorMeasure V).rnDeriv volume E →
      E ∈ schrodingerACSupport .dirichlet V := by
  exact ae_rnDeriv_pos_mono (weylVectorMeasure V) (schrodingerMeasure .dirichlet V)
    (schrodingerMeasure_maximal .dirichlet V (weylSolution V Complex.I))

theorem ae_robinWeyl_density_mem_schrodingerACSupport (V : BoundedRealPotential) (b : ℝ) :
    ∀ᵐ E : ℝ ∂volume, 0 < (robinWeylVectorMeasure V b).rnDeriv volume E →
      E ∈ schrodingerACSupport (.robin b) V := by
  exact ae_rnDeriv_pos_mono (robinWeylVectorMeasure V b) (schrodingerMeasure (.robin b) V)
    (schrodingerMeasure_maximal (.robin b) V (robinWeylSolution V b Complex.I))

@[expose] def commonWeylDensity (V : BoundedRealPotential) (E : ℝ) : ℝ≥0∞ :=
  min ((weylVectorMeasure V).rnDeriv volume E) ((robinWeylVectorMeasure V 0).rnDeriv volume E)

theorem commonWeylDensity_measurable (V : BoundedRealPotential) : Measurable (commonWeylDensity V) :=
  (Measure.measurable_rnDeriv _ _).min (Measure.measurable_rnDeriv _ _)

@[expose] def commonWeylMeasure (V : BoundedRealPotential) : Measure ℝ :=
  volume.withDensity (commonWeylDensity V)

theorem commonWeylMeasure_le (V : BoundedRealPotential) : commonWeylMeasure V ≤ weylVectorMeasure V :=
  (withDensity_mono (Filter.Eventually.of_forall fun _ => min_le_left _ _)).trans
    (Measure.withDensity_rnDeriv_le _ _)

theorem commonWeylMeasure_le_neumann (V : BoundedRealPotential) :
    commonWeylMeasure V ≤ robinWeylVectorMeasure V 0 :=
  (withDensity_mono (Filter.Eventually.of_forall fun _ => min_le_right _ _)).trans
    (Measure.withDensity_rnDeriv_le _ _)

instance commonWeylMeasure_finite (V : BoundedRealPotential) : IsFiniteMeasure (commonWeylMeasure V) :=
  isFiniteMeasure_of_le (weylVectorMeasure V) (commonWeylMeasure_le V)

theorem commonWeylMeasure_absolutelyContinuous (V : BoundedRealPotential) :
    commonWeylMeasure V ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _

theorem commonWeylMeasure_null_iff (V : BoundedRealPotential) (S : Set ℝ) :
    commonWeylMeasure V S=0 ↔
      volume (S ∩ {E | 0 < (weylVectorMeasure V).rnDeriv volume E})=0 := by
  rw [commonWeylMeasure, withDensity_apply_eq_zero (commonWeylDensity_measurable V)]
  have heq : {E | commonWeylDensity V E ≠ 0} ∩ S =ᵐ[volume]
      S ∩ {E | 0 < (weylVectorMeasure V).rnDeriv volume E} := by
    filter_upwards [ae_weylVectorMeasure_density_robin V 0] with E he
    apply propext
    change (commonWeylDensity V E ≠ 0 ∧ E ∈ S ↔
      E ∈ S ∧ 0 < (weylVectorMeasure V).rnDeriv volume E)
    have hd : commonWeylDensity V E ≠ 0 ↔ 0 < (weylVectorMeasure V).rnDeriv volume E := by
      constructor
      · intro h
        exact (lt_min_iff.mp (pos_iff_ne_zero.mpr h)).1
      · intro h
        exact ne_of_gt (lt_min h (he.mp h))
    rw [hd]
    exact and_comm
  rw [measure_congr heq]

end ACInstability.Continuum
