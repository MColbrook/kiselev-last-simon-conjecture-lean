module
public import ACInstability.SubmissionDefinitions
public import ACInstability.Potentials
public import ACInstability.DiscreteResults

/-! The literal analytic witnesses in the separately reviewable, Mathlib-only
submission interface. The same four actual potentials work for every exponent
and every cap. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped NNReal ENNReal
namespace ACInstability.Palomar

@[simp] theorem capHeight_eq (J : ℕ) : capHeight J=height (J+3) := rfl
@[simp] theorem capNat_actual (J : ℕ) : capNat perturbationSite J=cappedPerturbationSite J := rfl
@[simp] theorem capHalfLine_actual (J : ℕ) :
    capHalfLine continuumPerturbation J=cappedContinuumPerturbation J := rfl

@[simp] theorem capStart_eq (J : ℕ) : capStart J=blockStart J := by
  unfold capStart blockStart
  apply Finset.sum_congr rfl
  intro t ht
  exact (blockLength_eq_period_count t).symm

theorem analytic_actual : AnalyticWitness backgroundSite perturbationSite
    continuumBackground continuumPerturbation := by
  refine ⟨⟨⟨1/8,?_⟩,backgroundSite_tendsto_zero⟩,
    ⟨⟨height 3,?_⟩,perturbationSite_tendsto_zero⟩,
    ⟨continuumBackground_measurable,⟨1/8,?_⟩,continuumBackground_tendsto_zero⟩,
    ⟨continuumPerturbation_measurable,⟨height 3,?_⟩,continuumPerturbation_tendsto_zero⟩,
    (fun n => ⟨backgroundSite_nonneg n,perturbationSite_nonneg n⟩),
    (fun x _ => ⟨continuumBackground_nonneg x,continuumPerturbation_nonneg x⟩),
    perturbationSite_antitone,continuumPerturbation_antitone.antitoneOn _,
    (fun p hp => ⟨perturbationSite_rpow_summable p hp,continuumPerturbation_memLp p hp⟩),
    perturbationSite_not_summable,continuumPerturbation_lintegral_eq_top,
    (fun n x hx => ⟨continuumBackground_on_unit_cell n x hx,
      continuumPerturbation_on_unit_cell n x hx⟩),?_,?_,?_,
    backgroundSite_squared_not_summable,?_⟩
  · intro n
    rw [abs_of_nonneg (backgroundSite_nonneg n)]
    exact backgroundSite_le_eighth n
  · intro n
    rw [abs_of_nonneg (perturbationSite_nonneg n)]
    exact perturbationSite_le_first_height n
  · intro x _
    rw [abs_of_nonneg (continuumBackground_nonneg x)]
    exact continuumBackground_le_eighth x
  · intro x _
    rw [abs_of_nonneg (continuumPerturbation_nonneg x)]
    exact continuumPerturbation_le_first_height x
  · simpa only [capHeight_eq,Nat.zero_add] using perturbationSite_zero
  · simpa only [capHeight_eq,Nat.zero_add] using perturbationSite_eVariationOn
  · simpa only [capHeight_eq,Nat.zero_add] using continuumPerturbation_eVariationOn_closed
  · intro h
    exact continuumBackground_squared_not_integrableOn
      ((integrableOn_Ici_iff_integrableOn_Ioi
        (f:=fun x : ℝ => continuumBackground x^2) (b:=0)).mpr h)

theorem cappedSite_rpow_summable (J : ℕ) (p : ℝ) (hp : 1<p) :
    Summable (fun n : ℕ => cappedPerturbationSite J n^p) := by
  have hint : Integrable (fun n : ℕ => perturbationSite n^p) Measure.count := by
    apply integrable_count_iff.mpr
    convert perturbationSite_rpow_summable p hp using 1
    ext n
    exact Real.norm_of_nonneg (Real.rpow_nonneg (perturbationSite_nonneg n) p)
  have hi := cap_rpow_integrable Measure.count perturbationSite (measurable_of_countable _)
    perturbationSite_nonneg p hp hint J
  have hs := integrable_count_iff.mp hi
  convert hs using 1
  ext n
  exact (Real.norm_of_nonneg
    (Real.rpow_nonneg (cappedPerturbationSite_nonneg J n) p)).symm

theorem cappedSite_lpNorm_tendsto_zero (p : ℝ) (hp : 1<p) :
    Tendsto (fun J : ℕ => lpNorm (cappedPerturbationSite J) (ENNReal.ofReal p) Measure.count)
      atTop (nhds 0) := by
  have hint : Integrable (fun n : ℕ => perturbationSite n^p) Measure.count := by
    apply integrable_count_iff.mpr
    convert perturbationSite_rpow_summable p hp using 1
    ext n
    exact Real.norm_of_nonneg (Real.rpow_nonneg (perturbationSite_nonneg n) p)
  exact cap_lpNorm_tendsto_zero Measure.count perturbationSite (measurable_of_countable _)
    perturbationSite_nonneg p hp hint

theorem cappedHalfLine_lintegral_eq_top (J : ℕ) :
    (∫⁻ x, ENNReal.ofReal (cappedContinuumPerturbation J x) ∂halfMeasure)=∞ := by
  by_contra hne
  apply cappedContinuumPerturbation_not_integrableOn J
  exact (lintegral_ofReal_ne_top_iff_integrable
    (cappedContinuumPerturbation_measurable J).aestronglyMeasurable.restrict
    (Filter.Eventually.of_forall (cappedContinuumPerturbation_nonneg J))).mp hne

theorem cappedSite_norm_isGreatest (J : ℕ) :
    IsGreatest (range (fun n : ℕ => ‖cappedPerturbationSite J n‖)) (height (J+3)) := by
  refine ⟨⟨0,?_⟩,?_⟩
  · change ‖cappedPerturbationSite J 0‖=height (J+3)
    rw [cappedPerturbationSite_zero,Real.norm_of_nonneg (height_nonneg _)]
  · rintro a ⟨n,rfl⟩
    change ‖cappedPerturbationSite J n‖≤height (J+3)
    rw [Real.norm_of_nonneg (cappedPerturbationSite_nonneg J n)]
    exact min_le_right _ _

theorem cappedHalfLine_norm_isGreatest (J : ℕ) :
    IsGreatest (range (fun x : ℝ≥0 => ‖cappedContinuumPerturbation J x‖))
      (height (J+3)) := by
  refine ⟨⟨0,?_⟩,?_⟩
  · change ‖cappedContinuumPerturbation J (0:ℝ)‖=height (J+3)
    rw [cappedContinuumPerturbation_zero,Real.norm_of_nonneg (height_nonneg _)]
  · rintro a ⟨x,rfl⟩
    change ‖cappedContinuumPerturbation J x‖≤height (J+3)
    rw [Real.norm_of_nonneg (cappedContinuumPerturbation_nonneg J x)]
    exact min_le_right _ _

theorem cappedSite_eVariationOn (J : ℕ) :
    eVariationOn (cappedPerturbationSite J) univ=ENNReal.ofReal (height (J+3)) := by
  have h := antitone_nonnegative_eVariationOn_Ici_zero (cappedPerturbationSite J)
    (cappedPerturbationSite_antitone J) (fun n _ => cappedPerturbationSite_nonneg J n)
    (cappedPerturbationSite_tendsto_zero J)
  have hset : Ici (0:ℕ)=univ := by ext n; simp
  simpa only [hset,cappedPerturbationSite_zero] using h

theorem capped_actual : CappedWitness perturbationSite continuumPerturbation := by
  constructor
  · intro J
    simp only [capNat_actual,capHalfLine_actual,capHeight_eq]
    refine ⟨⟨⟨height (J+3),?_⟩,cappedPerturbationSite_tendsto_zero J⟩,
      ⟨cappedContinuumPerturbation_measurable J,⟨height (J+3),?_⟩,
        cappedContinuumPerturbation_tendsto_zero J⟩,
      cappedPerturbationSite_nonneg J,(fun x _ => cappedContinuumPerturbation_nonneg J x),
      cappedPerturbationSite_antitone J,(cappedContinuumPerturbation_antitone J).antitoneOn _,
      (fun p hp => ⟨cappedSite_rpow_summable J p hp,cappedContinuumPerturbation_memLp J p hp⟩),
      cappedPerturbationSite_not_summable J,cappedHalfLine_lintegral_eq_top J,
      cappedSite_norm_isGreatest J,cappedHalfLine_norm_isGreatest J,cappedSite_eVariationOn J,
      cappedContinuumPerturbation_eVariationOn_closed J,?_,?_⟩
    · intro n
      rw [abs_of_nonneg (cappedPerturbationSite_nonneg J n)]
      exact min_le_right _ _
    · intro x _
      rw [abs_of_nonneg (cappedContinuumPerturbation_nonneg J x)]
      exact min_le_right _ _
    · simpa only [capStart_eq] using cappedPerturbationSite_eq_on_tail J
    · simpa only [capStart_eq] using cappedContinuumPerturbation_eq_on_tail J
  · refine ⟨?_,?_⟩
    · simpa only [capHeight_eq] using shifted_height_tendsto_zero
    · intro p hp
      simpa only [capNat_actual,capHalfLine_actual,halfMeasure] using
        And.intro (cappedSite_lpNorm_tendsto_zero p hp)
          (cappedContinuumPerturbation_lpNorm_tendsto_zero p hp)
end ACInstability.Palomar
