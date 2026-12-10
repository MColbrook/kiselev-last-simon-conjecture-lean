module
public import ACInstability.Spectral.MeasurableBoundary
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! The finite AC moment measure on every compact energy interval. Empty
intervals (`a>b`) are included. The real density and support statements are
for the actual maximal spectral support of every fixed boundary. Moment
restriction below is only a measure-theoretic helper, not a spectral premise
of the final named Lemma2.2. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace ACInstability.Spectral
open ACInstability.Continuum

def intervalCommonMeasure (V : BoundedRealPotential) (a b : ℝ) : Measure ℝ :=
  (commonWeylMeasure V).restrict (Icc a b)

instance intervalCommonMeasure_finite (V : BoundedRealPotential) (a b : ℝ) :
    IsFiniteMeasure (intervalCommonMeasure V a b) := by
  unfold intervalCommonMeasure
  infer_instance

def intervalCommonDensity (V : BoundedRealPotential) (a b E : ℝ) : ℝ≥0∞ :=
  (Icc a b).indicator (commonWeylDensity V) E

theorem intervalCommonDensity_measurable (V : BoundedRealPotential) (a b : ℝ) :
    Measurable (intervalCommonDensity V a b) :=
  (commonWeylDensity_measurable V).indicator measurableSet_Icc

theorem intervalCommonMeasure_eq_withDensity (V : BoundedRealPotential) (a b : ℝ) :
    intervalCommonMeasure V a b=volume.withDensity (intervalCommonDensity V a b) := by
  change (volume.withDensity (commonWeylDensity V)).restrict (Icc a b)=
    volume.withDensity ((Icc a b).indicator (commonWeylDensity V))
  rw [restrict_withDensity measurableSet_Icc,withDensity_indicator measurableSet_Icc]

theorem intervalCommonDensity_ae_lt_top (V : BoundedRealPotential) (a b : ℝ) :
    ∀ᵐ E : ℝ ∂volume,intervalCommonDensity V a b E<∞ := by
  filter_upwards [Measure.rnDeriv_lt_top (weylVectorMeasure V) volume] with E hE
  by_cases hI : E∈Icc a b
  · rw [intervalCommonDensity,indicator_of_mem hI]
    exact (min_le_left _ _).trans_lt hE
  · simp only [intervalCommonDensity,indicator_of_notMem hI,ENNReal.zero_lt_top]

def intervalRealDensity (V : BoundedRealPotential) (a b E : ℝ) : ℝ :=
  (intervalCommonDensity V a b E).toReal

theorem intervalRealDensity_measurable (V : BoundedRealPotential) (a b : ℝ) :
    Measurable (intervalRealDensity V a b) :=
  (intervalCommonDensity_measurable V a b).ennreal_toReal

theorem intervalRealDensity_nonneg (V : BoundedRealPotential) (a b E : ℝ) :
    0 ≤ intervalRealDensity V a b E := ENNReal.toReal_nonneg

theorem intervalRealDensity_integrable (V : BoundedRealPotential) (a b : ℝ) :
    Integrable (intervalRealDensity V a b) volume := by
  apply integrable_toReal_of_lintegral_ne_top
    (intervalCommonDensity_measurable V a b).aemeasurable
  have hm : intervalCommonMeasure V a b univ=
      volume.withDensity (intervalCommonDensity V a b) univ :=
    congrArg (fun μ : Measure ℝ => μ univ) (intervalCommonMeasure_eq_withDensity V a b)
  rw [withDensity_apply _ MeasurableSet.univ] at hm
  simp only [Measure.restrict_univ] at hm
  rw [← hm]
  exact measure_ne_top _ _

theorem intervalRealDensity_eq_zero_of_not_mem (V : BoundedRealPotential)
    (a b E : ℝ) (hE : E∉Icc a b) : intervalRealDensity V a b E=0 := by
  rw [intervalRealDensity,intervalCommonDensity,indicator_of_notMem hE,ENNReal.toReal_zero]

theorem intervalCommonMeasure_eq_realDensity (V : BoundedRealPotential) (a b : ℝ) :
    intervalCommonMeasure V a b=
      volume.withDensity (fun E => ENNReal.ofReal (intervalRealDensity V a b E)) := by
  rw [intervalCommonMeasure_eq_withDensity]
  apply withDensity_congr_ae
  filter_upwards [intervalCommonDensity_ae_lt_top V a b] with E hE
  exact (ENNReal.ofReal_toReal hE.ne).symm

theorem intervalRealDensity_pos_iff_acSupport (V : BoundedRealPotential)
    (a b : ℝ) (boundary : LeftBoundary) :
    ∀ᵐ E : ℝ ∂volume,0 < intervalRealDensity V a b E ↔
      E∈Icc a b ∧ E∈schrodingerACSupport boundary V := by
  filter_upwards [intervalCommonDensity_ae_lt_top V a b,
    commonWeylDensity_pos_iff_acSupport_measurable V,
    ae_schrodingerACSupport_eq_dirichlet_measurable V boundary] with E hfin hpos hboundary
  rw [intervalRealDensity,ENNReal.toReal_pos_iff]
  by_cases hI : E∈Icc a b
  · rw [intervalCommonDensity,indicator_of_mem hI]
    have hfin' : commonWeylDensity V E<∞ := by
      simpa only [intervalCommonDensity,indicator_of_mem hI] using hfin
    exact ⟨fun h => ⟨hI,hboundary.mpr (hpos.mp h.1)⟩,
      fun h => ⟨hpos.mpr (hboundary.mp h.2),hfin'⟩⟩
  · simp only [intervalCommonDensity,indicator_of_notMem hI,lt_self_iff_false,false_and,
      hI,false_and]

theorem intervalCommonMeasure_ae_mem (V : BoundedRealPotential) (a b : ℝ) :
    ∀ᵐ E : ℝ ∂intervalCommonMeasure V a b,E∈Icc a b :=
  ae_restrict_mem measurableSet_Icc

theorem intervalCommonMeasure_univ_null_iff (V : BoundedRealPotential)
    (a b : ℝ) (boundary : LeftBoundary) :
    intervalCommonMeasure V a b univ=0 ↔
      volume (Icc a b∩schrodingerACSupport boundary V)=0 := by
  have heq : Icc a b∩schrodingerACSupport .dirichlet V =ᵐ[volume]
      Icc a b∩schrodingerACSupport boundary V := by
    filter_upwards [ae_schrodingerACSupport_eq_dirichlet_measurable V boundary] with E hE
    exact propext (and_congr Iff.rfl hE.symm)
  rw [intervalCommonMeasure,Measure.restrict_apply_univ,
    commonWeylMeasure_null_iff_acSupport_measurable,measure_congr heq]

def intervalRadius (a b : ℝ) : ℝ := max |a| |b|

theorem intervalRadius_nonneg (a b : ℝ) : 0 ≤ intervalRadius a b :=
  (abs_nonneg a).trans (le_max_left _ _)

theorem interval_subset_symmetric (a b : ℝ) :
    Icc a b⊆Icc (-intervalRadius a b) (intervalRadius a b) := by
  intro E hE
  have ha := neg_abs_le a
  have hb := le_abs_self b
  have hRa : |a| ≤ intervalRadius a b := le_max_left _ _
  have hRb : |b| ≤ intervalRadius a b := le_max_right _ _
  constructor <;> linarith [hE.1,hE.2]

theorem interval_moment_restriction (ν : Measure ℝ) (a b C : ℝ) (f : ℝ → ℝ)
    (hint : IntegrableOn f (Icc (-intervalRadius a b) (intervalRadius a b)) ν)
    (hpos : ∀ E,0≤f E)
    (hbound : (∫ E in Icc (-intervalRadius a b) (intervalRadius a b),f E ∂ν)≤C) :
    IntegrableOn f (Icc a b) ν ∧ (∫ E in Icc a b,f E ∂ν)≤C := by
  have hmeasure : ν.restrict (Icc a b)≤
      ν.restrict (Icc (-intervalRadius a b) (intervalRadius a b)) :=
    Measure.restrict_mono (interval_subset_symmetric a b) le_rfl
  have hi : Integrable f (ν.restrict (Icc (-intervalRadius a b) (intervalRadius a b))) := hint
  exact ⟨hi.mono_measure hmeasure,
    (integral_mono_measure hmeasure (Eventually.of_forall hpos) hi).trans hbound⟩

end ACInstability.Spectral
