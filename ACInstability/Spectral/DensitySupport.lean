module
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ACInstability.Spectral

/-- Absolute continuity of finite scalar measures preserves the inclusion of
their Lebesgue AC-density positivity sets, modulo Lebesgue-null sets. -/
theorem ae_rnDeriv_pos_mono (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) :
    ∀ᵐ E : ℝ ∂volume, 0 < μ.rnDeriv volume E → 0 < ν.rnDeriv volume E := by
  let α := (volume : Measure ℝ).withDensity (μ.rnDeriv volume)
  let β := (volume : Measure ℝ).withDensity (ν.rnDeriv volume)
  have hαμ : α ≪ μ := Measure.absolutelyContinuous_of_le (Measure.withDensity_rnDeriv_le _ _)
  have hαvol : α ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous _ _
  have hαβ : α ≪ β := (hαμ.trans hμν).withDensity_rnDeriv hαvol
  have hβzero : β {E | ν.rnDeriv volume E=0}=0 := by
    change (volume.withDensity (ν.rnDeriv volume)) {E | ν.rnDeriv volume E=0}=0
    rw [withDensity_apply_eq_zero (Measure.measurable_rnDeriv _ _)]
    have heq : {E | ν.rnDeriv volume E ≠ 0} ∩ {E | ν.rnDeriv volume E=0} = ∅ := by
      apply Set.ext
      intro E
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, and_not_self_iff]
      tauto
    rw [heq, measure_empty]
  have hαzero := hαβ hβzero
  change (volume.withDensity (μ.rnDeriv volume)) {E | ν.rnDeriv volume E=0}=0 at hαzero
  rw [withDensity_apply_eq_zero (Measure.measurable_rnDeriv _ _)] at hαzero
  apply ae_iff.mpr
  have heq : {E | ¬ (0 < μ.rnDeriv volume E → 0 < ν.rnDeriv volume E)} =
      {E | μ.rnDeriv volume E ≠ 0} ∩ {E | ν.rnDeriv volume E=0} := by
    apply Set.ext
    intro E
    simp only [mem_ofPred_eq, not_imp, not_lt, nonpos_iff_eq_zero, mem_inter_iff,
      pos_iff_ne_zero, not_not]
  simpa only [heq] using hαzero

/-- In particular, changing the choice of finite maximal scalar spectral
measure cannot change the AC support modulo Lebesgue-null sets. -/
theorem ae_rnDeriv_pos_iff_of_mutual_ac (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    ∀ᵐ E : ℝ ∂volume, 0 < μ.rnDeriv volume E ↔ 0 < ν.rnDeriv volume E := by
  filter_upwards [ae_rnDeriv_pos_mono μ ν hμν, ae_rnDeriv_pos_mono ν μ hνμ] with E h1 h2
  exact ⟨h1,h2⟩

end ACInstability.Spectral
