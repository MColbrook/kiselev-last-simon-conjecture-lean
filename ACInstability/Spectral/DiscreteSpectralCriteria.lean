module
public import ACInstability.Spectral.EndpointCriterion
public import ACInstability.Operators.DiscreteBoundary

/-! Full discrete Lemma2.2 and Proposition2.3 on arbitrary compact energy
intervals, including empty intervals, with the actual half-line Jacobi
transfers and every fixed represented boundary condition. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction Matrix.Norms.L2Operator
namespace ACInstability.Spectral
open ACInstability.Transfer

def discreteIntervalMeasure (v : ℕ →ᵇ ℝ) (a b : ℝ) : Measure ℝ :=
  (commonACMeasure v).restrict (Icc a b)

instance discreteIntervalMeasure_finite (v : ℕ →ᵇ ℝ) (a b : ℝ) :
    IsFiniteMeasure (discreteIntervalMeasure v a b) := by
  unfold discreteIntervalMeasure
  infer_instance

def discreteIntervalWeight (v : ℕ →ᵇ ℝ) (a b E : ℝ) : ℝ≥0∞ :=
  (Icc a b).indicator (commonACDensity v) E

theorem discreteIntervalWeight_measurable (v : ℕ →ᵇ ℝ) (a b : ℝ) :
    Measurable (discreteIntervalWeight v a b) :=
  (commonACDensity_measurable v).indicator measurableSet_Icc

theorem discreteIntervalWeight_ae_lt_top (v : ℕ →ᵇ ℝ) (a b : ℝ) :
    ∀ᵐ E : ℝ ∂volume,discreteIntervalWeight v a b E<∞ := by
  filter_upwards [Measure.rnDeriv_lt_top (discreteMeasure v) volume] with E hE
  by_cases hI : E∈Icc a b
  · rw [discreteIntervalWeight,indicator_of_mem hI]
    exact (min_le_left _ _).trans_lt hE
  · simp only [discreteIntervalWeight,indicator_of_notMem hI,ENNReal.zero_lt_top]

theorem discreteIntervalMeasure_eq_withDensity (v : ℕ →ᵇ ℝ) (a b : ℝ) :
    discreteIntervalMeasure v a b=volume.withDensity (discreteIntervalWeight v a b) := by
  change (volume.withDensity (commonACDensity v)).restrict (Icc a b)=
    volume.withDensity ((Icc a b).indicator (commonACDensity v))
  rw [restrict_withDensity measurableSet_Icc,withDensity_indicator measurableSet_Icc]

def discreteIntervalRealDensity (v : ℕ →ᵇ ℝ) (a b E : ℝ) : ℝ :=
  (discreteIntervalWeight v a b E).toReal

theorem discreteIntervalRealDensity_measurable (v : ℕ →ᵇ ℝ) (a b : ℝ) :
    Measurable (discreteIntervalRealDensity v a b) :=
  (discreteIntervalWeight_measurable v a b).ennreal_toReal

theorem discreteIntervalRealDensity_integrable (v : ℕ →ᵇ ℝ) (a b : ℝ) :
    Integrable (discreteIntervalRealDensity v a b) volume := by
  apply integrable_toReal_of_lintegral_ne_top
    (discreteIntervalWeight_measurable v a b).aemeasurable
  have hm : discreteIntervalMeasure v a b univ=
      volume.withDensity (discreteIntervalWeight v a b) univ :=
    congrArg (fun μ : Measure ℝ => μ univ) (discreteIntervalMeasure_eq_withDensity v a b)
  rw [withDensity_apply _ MeasurableSet.univ] at hm
  simp only [Measure.restrict_univ] at hm
  rw [← hm]
  exact measure_ne_top _ _

theorem discreteIntervalMeasure_eq_realDensity (v : ℕ →ᵇ ℝ) (a b : ℝ) :
    discreteIntervalMeasure v a b=
      volume.withDensity (fun E => ENNReal.ofReal (discreteIntervalRealDensity v a b E)) := by
  rw [discreteIntervalMeasure_eq_withDensity]
  apply withDensity_congr_ae
  filter_upwards [discreteIntervalWeight_ae_lt_top v a b] with E hE
  exact (ENNReal.ofReal_toReal hE.ne).symm

theorem discreteIntervalRealDensity_pos_iff_acSupport (v : ℕ →ᵇ ℝ)
    (a b : ℝ) (boundary : Discrete.LeftBoundary) :
    ∀ᵐ E : ℝ ∂volume,0 < discreteIntervalRealDensity v a b E ↔
      E∈Icc a b ∧ E∈Discrete.boundaryACSupport v boundary := by
  filter_upwards [discreteIntervalWeight_ae_lt_top v a b,commonACDensity_support v,
    Discrete.ae_boundaryACSupport_eq v boundary] with E hfin hcommon hboundary
  have hpos : 0<commonACDensity v E ↔ E∈discreteACSupport v := by
    rw [pos_iff_ne_zero,hcommon]
  rw [discreteIntervalRealDensity,ENNReal.toReal_pos_iff]
  by_cases hI : E∈Icc a b
  · rw [discreteIntervalWeight,indicator_of_mem hI]
    have hfin' : commonACDensity v E<∞ := by
      simpa only [discreteIntervalWeight,indicator_of_mem hI] using hfin
    exact ⟨fun h => ⟨hI,hboundary.mpr (hpos.mp h.1)⟩,
      fun h => ⟨hpos.mpr (hboundary.mp h.2),hfin'⟩⟩
  · simp only [discreteIntervalWeight,indicator_of_notMem hI,lt_self_iff_false,false_and,
      hI,false_and]

theorem discrete_interval_transfer_integrable (v : ℕ →ᵇ ℝ) (a b : ℝ) (n : ℕ) :
    Integrable (fun E => ‖discreteTransfer v E n‖^2) (discreteIntervalMeasure v a b) :=
  (commonACMeasure_transfer_integrable v n).mono_measure Measure.restrict_le_self

theorem discrete_interval_transfer_moment (v : ℕ →ᵇ ℝ) (a b : ℝ) (n : ℕ) :
    (∫ E,‖discreteTransfer v E n‖^2 ∂discreteIntervalMeasure v a b)≤4 :=
  (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun E => sq_nonneg _)
    (commonACMeasure_transfer_integrable v n)).trans (commonACMeasure_transfer_moment v n)

theorem lemma_2_2_discrete (v : ℕ →ᵇ ℝ) (a b : ℝ) :
    ∃ (ν : Measure ℝ) (h : ℝ → ℝ) (C : ℝ),
      IsFiniteMeasure ν ∧ Measurable h ∧ Integrable h volume ∧ (∀ E,0≤h E) ∧
      ν=volume.withDensity (fun E => ENNReal.ofReal (h E)) ∧
      (∀ E,E∉Icc a b → h E=0) ∧
      (∀ boundary : Discrete.LeftBoundary,∀ᵐ E : ℝ ∂volume,
        0<h E ↔ E∈Icc a b ∧ E∈Discrete.boundaryACSupport v boundary) ∧
      0<C ∧ ∀ n : ℕ,Integrable (fun E => ‖discreteTransfer v E n‖^2) ν ∧
        (∫ E,‖discreteTransfer v E n‖^2 ∂ν)≤C := by
  refine ⟨discreteIntervalMeasure v a b,discreteIntervalRealDensity v a b,4,inferInstance,
    discreteIntervalRealDensity_measurable v a b,discreteIntervalRealDensity_integrable v a b,
    (fun E => ENNReal.toReal_nonneg),discreteIntervalMeasure_eq_realDensity v a b,?_,
    discreteIntervalRealDensity_pos_iff_acSupport v a b,by norm_num,?_⟩
  · intro E hE
    rw [discreteIntervalRealDensity,discreteIntervalWeight,indicator_of_notMem hE,
      ENNReal.toReal_zero]
  · intro n
    exact ⟨discrete_interval_transfer_integrable v a b n,discrete_interval_transfer_moment v a b n⟩

theorem proposition_2_3_discrete (v : ℕ →ᵇ ℝ) (a b : ℝ)
    (m : ℕ → ℕ) (M : ℕ → ℝ) (x : ℕ → ℕ → ℕ)
    (_ordered : ∀ j,StrictMonoOn (x j) (Iic (m j))) (_positive : ∀ j,0<M j)
    (relativeGrowth : ∀ j,∀ E∈Icc a b,∃ s,s<m j ∧
      M j≤‖discreteTransfer v E (x j (s+1))*(discreteTransfer v E (x j s))⁻¹‖)
    (growth : Tendsto (fun j => M j/((m j : ℝ)+1)) atTop atTop)
    (boundary : Discrete.LeftBoundary) : volume (Icc a b∩Discrete.boundaryACSupport v boundary)=0 := by
  have hD := discreteACSupport_null_of_eventual_endpoint_growth v (Icc a b) measurableSet_Icc
    m M x (Eventually.of_forall relativeGrowth) growth
  have heq : Icc a b∩Discrete.boundaryACSupport v boundary =ᵐ[volume]
      Icc a b∩discreteACSupport v := by
    filter_upwards [Discrete.ae_boundaryACSupport_eq v boundary] with E hE
    exact propext (and_congr Iff.rfl hE)
  exact (measure_congr heq).trans hD

end ACInstability.Spectral
