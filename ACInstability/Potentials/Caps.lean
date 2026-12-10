module

public import ACInstability.Potentials.Lp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The literal capped perturbations in Remark 4.1. Here `J` corresponds to
the paper's cutoff index `J+3`. The same background is used for every cutoff. -/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace ACInstability

@[expose] def cappedPerturbationSite (J n : ℕ) : ℝ :=
  min (perturbationSite n) (height (J + 3))

@[expose] def cappedContinuumPerturbation (J : ℕ) (x : ℝ) : ℝ :=
  min (continuumPerturbation x) (height (J + 3))

@[expose] def cappedDiscretePerturbation (J : ℕ) (n : ℕ+) : ℝ :=
  min (discretePerturbation n) (height (J + 3))

theorem shifted_height_tendsto_zero : Tendsto (fun J : ℕ => height (J + 3)) atTop (nhds 0) :=
  height_tendsto_zero.comp (tendsto_add_atTop_nat 3)

theorem cappedPerturbationSite_nonneg (J n : ℕ) : 0 ≤ cappedPerturbationSite J n :=
  le_min (perturbationSite_nonneg n) (height_nonneg _)

theorem cappedContinuumPerturbation_nonneg (J : ℕ) (x : ℝ) :
    0 ≤ cappedContinuumPerturbation J x :=
  le_min (continuumPerturbation_nonneg x) (height_nonneg _)

theorem cappedContinuumPerturbation_measurable (J : ℕ) :
    Measurable (cappedContinuumPerturbation J) :=
  continuumPerturbation_measurable.min measurable_const

theorem cappedPerturbationSite_antitone (J : ℕ) : Antitone (cappedPerturbationSite J) :=
  fun _n _m hnm => min_le_min_right _ (perturbationSite_antitone hnm)

theorem cappedContinuumPerturbation_antitone (J : ℕ) : Antitone (cappedContinuumPerturbation J) :=
  fun _x _y hxy => min_le_min_right _ (continuumPerturbation_antitone hxy)

theorem cappedPerturbationSite_eq_on_tail (J n : ℕ) (hn : blockStart J ≤ n) :
    cappedPerturbationSite J n = perturbationSite n := by
  apply min_eq_left
  exact (perturbationSite_le_height n).trans
    (shifted_height_antitone ((blockStart_le_iff J n).mp hn))

theorem cappedContinuumPerturbation_eq_on_tail (J : ℕ) (x : ℝ)
    (hx : (blockStart J : ℝ) ≤ x) :
    cappedContinuumPerturbation J x = continuumPerturbation x := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  exact cappedPerturbationSite_eq_on_tail J ⌊x⌋₊ ((Nat.le_floor_iff hx0).mpr hx)

theorem perturbationSite_zero : perturbationSite 0 = height 3 := by
  simpa using perturbationSite_at_start 0

theorem cappedPerturbationSite_zero (J : ℕ) : cappedPerturbationSite J 0 = height (J + 3) := by
  unfold cappedPerturbationSite
  rw [perturbationSite_zero]
  exact min_eq_right (shifted_height_antitone (Nat.zero_le J))

theorem cappedContinuumPerturbation_zero (J : ℕ) :
    cappedContinuumPerturbation J 0 = height (J + 3) := by
  change cappedPerturbationSite J ⌊(0 : ℝ)⌋₊ = height (J + 3)
  rw [Nat.floor_zero]
  exact cappedPerturbationSite_zero J

/-- The literal supremum norm is the cap height: the actual norms attain this
greatest value at `x=0` on the half-line. -/
theorem cappedContinuumPerturbation_norm_isGreatest (J : ℕ) :
    IsGreatest (Set.range (fun x : ℝ≥0 => ‖cappedContinuumPerturbation J (x : ℝ)‖))
      (height (J + 3)) := by
  constructor
  · exact ⟨0, by simp [cappedContinuumPerturbation_zero, Real.norm_of_nonneg (height_nonneg _)]⟩
  · rintro y ⟨x, rfl⟩
    change ‖cappedContinuumPerturbation J (x : ℝ)‖ ≤ height (J + 3)
    rw [Real.norm_of_nonneg (cappedContinuumPerturbation_nonneg J x)]
    exact min_le_right _ _

theorem cappedContinuumPerturbation_tendsto_zero (J : ℕ) :
    Tendsto (cappedContinuumPerturbation J) atTop (nhds 0) := by
  exact squeeze_zero (cappedContinuumPerturbation_nonneg J)
    (fun _ => min_le_left _ _) continuumPerturbation_tendsto_zero

theorem cap_value_tendsto_zero (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun J : ℕ => min a (height (J + 3))) atTop (nhds 0) :=
  squeeze_zero (fun _J => le_min ha (height_nonneg _))
    (fun J => min_le_right a (height (J + 3))) shifted_height_tendsto_zero

section GenericMeasure

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : Measurable f) (hnonneg : ∀ x, 0 ≤ f x) (p : ℝ) (hp : 1 < p)
    (hint : Integrable (fun x => f x ^ p) μ)

include hf hnonneg hp hint

theorem cap_rpow_integrable (J : ℕ) :
    Integrable (fun x => min (f x) (height (J + 3)) ^ p) μ := by
  apply hint.mono' ((hf.min measurable_const).pow_const p).aestronglyMeasurable
  filter_upwards [] with x
  have hcap : 0 ≤ min (f x) (height (J + 3)) := le_min (hnonneg x) (height_nonneg _)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hcap p)]
  exact Real.rpow_le_rpow hcap (min_le_left _ _) (by linarith)

theorem cap_rpow_integral_tendsto_zero :
    Tendsto (fun J : ℕ => ∫ x, min (f x) (height (J + 3)) ^ p ∂μ) atTop (nhds 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun J x => min (f x) (height (J + 3)) ^ p) (f := fun _ => (0 : ℝ))
    (fun x => f x ^ p)
    (fun J => ((hf.min measurable_const).pow_const p).aestronglyMeasurable) hint
    (fun J => Filter.Eventually.of_forall fun x => by
      have hcap : 0 ≤ min (f x) (height (J + 3)) := le_min (hnonneg x) (height_nonneg _)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hcap p)]
      exact Real.rpow_le_rpow hcap (min_le_left _ _) (by linarith))
    (Filter.Eventually.of_forall fun x =>
      (cap_value_tendsto_zero (f x) (hnonneg x)).rpow_const_nhds_zero (by linarith))
  simpa only [integral_zero] using h

theorem cap_lpNorm_tendsto_zero :
    Tendsto (fun J : ℕ => lpNorm (fun x => min (f x) (height (J + 3)))
      (ENNReal.ofReal p) μ) atTop (nhds 0) := by
  have hp0 : 0 < p := by linarith
  have hnorm (J : ℕ) : lpNorm (fun x => min (f x) (height (J + 3))) (ENNReal.ofReal p) μ =
      (∫ x, min (f x) (height (J + 3)) ^ p ∂μ) ^ p⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity : ENNReal.ofReal p ≠ 0)
      ENNReal.ofReal_ne_top (hf.min measurable_const).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hp0.le,
      Real.norm_of_nonneg (le_min (hnonneg _) (height_nonneg _))]
  simp_rw [hnorm]
  exact (cap_rpow_integral_tendsto_zero μ f hf hnonneg p hp hint).rpow_const_nhds_zero
    (inv_pos.mpr hp0)

end GenericMeasure

theorem cappedContinuumPerturbation_rpow_integrable (J : ℕ) (p : ℝ) (hp : 1 < p) :
    IntegrableOn (fun x => cappedContinuumPerturbation J x ^ p) (Ioi (0 : ℝ)) :=
  cap_rpow_integrable (volume.restrict (Ioi (0 : ℝ))) continuumPerturbation
    continuumPerturbation_measurable continuumPerturbation_nonneg p hp
    (continuumPerturbation_rpow_integrableOn_open p hp) J

theorem cappedContinuumPerturbation_memLp (J : ℕ) (p : ℝ) (hp : 1 < p) :
    MemLp (cappedContinuumPerturbation J) (ENNReal.ofReal p)
      (volume.restrict (Ioi (0 : ℝ))) := by
  apply (continuumPerturbation_memLp p hp).mono'
    (cappedContinuumPerturbation_measurable J).aestronglyMeasurable.restrict
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (cappedContinuumPerturbation_nonneg J x)]
    exact min_le_left _ _

theorem cappedPerturbationSite_not_summable (J : ℕ) : ¬ Summable (cappedPerturbationSite J) := by
  intro hs
  have hshift := (summable_nat_add_iff (blockStart J)).mpr hs
  have hwshift : Summable (fun n : ℕ => perturbationSite (n + blockStart J)) := by
    convert hshift using 1
    ext n
    exact (cappedPerturbationSite_eq_on_tail J (n + blockStart J) (by omega)).symm
  exact perturbationSite_not_summable ((summable_nat_add_iff (blockStart J)).mp hwshift)

theorem cappedContinuumPerturbation_not_integrableOn (J : ℕ) :
    ¬ IntegrableOn (cappedContinuumPerturbation J) (Ioi (0 : ℝ)) := by
  intro hi
  have hic : IntegrableOn (cappedContinuumPerturbation J) (Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (f := cappedContinuumPerturbation J) (b := (0 : ℝ))).mpr hi
  have hs := (integrableOn_unit_lift_iff (cappedPerturbationSite J)).mp hic
  apply cappedPerturbationSite_not_summable J
  convert hs using 1
  ext n
  exact (Real.norm_of_nonneg (cappedPerturbationSite_nonneg J n)).symm

/-- The standard real Lp norms of the actual capped perturbations converge to
zero for every fixed real `p>1`. -/
theorem cappedContinuumPerturbation_lpNorm_tendsto_zero (p : ℝ) (hp : 1 < p) :
    Tendsto (fun J : ℕ => lpNorm (cappedContinuumPerturbation J) (ENNReal.ofReal p)
      (volume.restrict (Ioi (0 : ℝ)))) atTop (nhds 0) :=
  cap_lpNorm_tendsto_zero (volume.restrict (Ioi (0 : ℝ))) continuumPerturbation
    continuumPerturbation_measurable continuumPerturbation_nonneg p hp
    (continuumPerturbation_rpow_integrableOn_open p hp)

theorem cappedDiscretePerturbation_lpNorm_tendsto_zero (p : ℝ) (hp : 1 < p) :
    Tendsto (fun J : ℕ => lpNorm (cappedDiscretePerturbation J) (ENNReal.ofReal p)
      Measure.count) atTop (nhds 0) := by
  have hint : Integrable (fun n : ℕ+ => discretePerturbation n ^ p) Measure.count := by
    apply integrable_count_iff.mpr
    convert discretePerturbation_rpow_summable p hp using 1
    ext n
    exact Real.norm_of_nonneg (Real.rpow_nonneg (discretePerturbation_nonneg n) p)
  exact cap_lpNorm_tendsto_zero Measure.count discretePerturbation
    (measurable_of_countable _) discretePerturbation_nonneg p hp hint

end ACInstability
