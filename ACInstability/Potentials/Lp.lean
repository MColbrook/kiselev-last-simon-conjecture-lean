module

public import ACInstability.Potentials.Integrability
public import Mathlib.Data.PNat.Equiv

/-! Standard `MemLp` formulations and the positive-indexed lattice versions. -/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ACInstability

/-- The standard discrete measurable structure on the countable positive naturals. -/
instance pnatMeasurableSpace : MeasurableSpace ℕ+ := ⊤

instance pnatMeasurableSingletonClass : MeasurableSingletonClass ℕ+ :=
  ⟨fun _ => trivial⟩

theorem continuumPerturbation_memLp (p : ℝ) (hp : 1 < p) :
    MemLp continuumPerturbation (ENNReal.ofReal p) (volume.restrict (Ioi (0 : ℝ))) := by
  have hp0 : 0 < p := by linarith
  apply (integrable_norm_rpow_iff
    continuumPerturbation_measurable.aestronglyMeasurable.restrict
    (by positivity : ENNReal.ofReal p ≠ 0) ENNReal.ofReal_ne_top).mp
  simpa only [IntegrableOn, ENNReal.toReal_ofReal hp0.le,
    Real.norm_of_nonneg (continuumPerturbation_nonneg _)] using
    continuumPerturbation_rpow_integrableOn_open p hp

/-- The divergent first integral, represented as the nonnegative Lebesgue
integral, is literally positive infinity. -/
theorem continuumPerturbation_lintegral_eq_top :
    (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (continuumPerturbation x)) = ∞ := by
  by_contra hne
  apply continuumPerturbation_not_integrableOn_open
  exact (lintegral_ofReal_ne_top_iff_integrable
    continuumPerturbation_measurable.aestronglyMeasurable.restrict
    (Filter.Eventually.of_forall continuumPerturbation_nonneg)).mp hne

theorem discretePerturbation_nonneg (n : ℕ+) : 0 ≤ discretePerturbation n :=
  perturbationSite_nonneg _

theorem discreteBackground_nonneg (n : ℕ+) : 0 ≤ discreteBackground n :=
  backgroundSite_nonneg _

theorem discretePerturbation_antitone : Antitone discretePerturbation := by
  intro n m hnm
  exact perturbationSite_antitone (Nat.sub_le_sub_right (show (n : ℕ) ≤ (m : ℕ) from hnm) 1)

theorem discretePerturbation_rpow_summable (p : ℝ) (hp : 1 < p) :
    Summable (fun n : ℕ+ => discretePerturbation n ^ p) := by
  exact Equiv.pnatEquivNat.summable_iff.mpr (perturbationSite_rpow_summable p hp)

theorem discretePerturbation_not_summable : ¬ Summable discretePerturbation := by
  intro hs
  exact perturbationSite_not_summable (Equiv.pnatEquivNat.summable_iff.mp hs)

theorem pnatPred_tendsto_atTop : Tendsto (fun n : ℕ+ => (n : ℕ) - 1) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [eventually_ge_atTop (⟨N + 1, by omega⟩ : ℕ+)] with n hn
  have hnat : N + 1 ≤ (n : ℕ) := hn
  omega

theorem discreteBackground_tendsto_zero : Tendsto discreteBackground atTop (nhds 0) :=
  backgroundSite_tendsto_zero.comp pnatPred_tendsto_atTop

theorem discretePerturbation_tendsto_zero : Tendsto discretePerturbation atTop (nhds 0) :=
  perturbationSite_tendsto_zero.comp pnatPred_tendsto_atTop

theorem discretePerturbation_memLp (p : ℝ) (hp : 1 < p) :
    MemLp discretePerturbation (ENNReal.ofReal p) Measure.count := by
  have hp0 : 0 < p := by linarith
  apply (integrable_norm_rpow_iff
    (measurable_of_countable discretePerturbation).aestronglyMeasurable
    (by positivity : ENNReal.ofReal p ≠ 0) ENNReal.ofReal_ne_top).mp
  apply integrable_count_iff.mpr
  convert discretePerturbation_rpow_summable p hp using 1
  ext n
  simp only [ENNReal.toReal_ofReal hp0.le,
    Real.norm_of_nonneg (discretePerturbation_nonneg n),
    Real.norm_of_nonneg (Real.rpow_nonneg (discretePerturbation_nonneg n) p)]

end ACInstability
