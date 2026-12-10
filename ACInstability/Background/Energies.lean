module

public import ACInstability.Background.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The actual energy parameters `E=2 cos k` and `E=k²`. Null exceptional
wave-number sets map to null energy sets by checked Lipschitz estimates. -/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter

namespace ACInstability.Background

/-- The literal eventual small-sine exclusion, without any spectral predicate. -/
@[expose] def EventuallyGoodWave (k : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop, Real.sqrt (barrierHeight j) ≤ |Real.sin ((period j : ℝ) * k)|

@[expose] def exceptionalWaves : Set ℝ := {k | 0 ≤ k ∧ ¬ EventuallyGoodWave k}

theorem exceptionalWaves_volume_zero : volume exceptionalWaves = 0 := by
  have hae : ∀ᵐ k : ℝ ∂volume, k ∉ exceptionalWaves := by
    filter_upwards [ae_eventually_wave_good] with k hk hbad
    exact hbad.2 (hk hbad.1)
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hae

/-- A standard null-image theorem, reusing Mathlib's exact identification of
one-dimensional Hausdorff measure with Lebesgue measure. -/
theorem lipschitzOn_volume_image_zero {K : ℝ≥0} {f : ℝ → ℝ} {s : Set ℝ}
    (hf : LipschitzOnWith K f s) (hs : volume s = 0) : volume (f '' s) = 0 := by
  have h := hf.hausdorffMeasure_image_le (d := 1) (by norm_num)
  simp only [MeasureTheory.hausdorffMeasure_real, hs, mul_zero] at h
  exact le_antisymm h bot_le

theorem twice_cos_lipschitz : LipschitzWith (2 : ℝ≥0) (fun k : ℝ => 2 * Real.cos k) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  change |2 * Real.cos x - 2 * Real.cos y| ≤ (2 : ℝ) * |x - y|
  rw [show 2 * Real.cos x - 2 * Real.cos y = 2 * (Real.cos x - Real.cos y) by ring, abs_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le x y) (by norm_num)

@[expose] def exceptionalDiscreteEnergies : Set ℝ :=
  {E | E ∈ Ioo (-2 : ℝ) 2 ∧ ¬ EventuallyGoodWave (Real.arccos (E / 2))}

theorem exceptionalDiscreteEnergies_subset_image :
    exceptionalDiscreteEnergies ⊆ (fun k : ℝ => 2 * Real.cos k) '' exceptionalWaves := by
  intro E hE
  refine ⟨Real.arccos (E / 2), ⟨Real.arccos_nonneg _, hE.2⟩, ?_⟩
  have hlower : -1 ≤ E / 2 := by linarith [hE.1.1]
  have hupper : E / 2 ≤ 1 := by linarith [hE.1.2]
  change 2 * Real.cos (Real.arccos (E / 2)) = E
  rw [Real.cos_arccos hlower hupper]
  ring

theorem exceptionalDiscreteEnergies_volume_zero : volume exceptionalDiscreteEnergies = 0 :=
  measure_mono_null exceptionalDiscreteEnergies_subset_image
    (lipschitzOn_volume_image_zero twice_cos_lipschitz.lipschitzOnWith exceptionalWaves_volume_zero)

/-- The paper's exact discrete good-sine condition at almost every actual
energy in `(-2,2)`. -/
theorem ae_eventually_discrete_energy_good :
    ∀ᵐ E : ℝ ∂volume, E ∈ Ioo (-2 : ℝ) 2 →
      ∀ᶠ j : ℕ in atTop, Real.sqrt (barrierHeight j) ≤
        |Real.sin ((period j : ℝ) * Real.arccos (E / 2))| := by
  have hae : ∀ᵐ E : ℝ ∂volume, E ∉ exceptionalDiscreteEnergies := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using exceptionalDiscreteEnergies_volume_zero
  filter_upwards [hae] with E hE hband
  by_contra hbad
  exact hE ⟨hband, hbad⟩

theorem square_lipschitzOn_nat_interval (N : ℕ) :
    LipschitzOnWith (2 * (N : ℝ≥0)) (fun k : ℝ => k ^ 2) (Icc (0 : ℝ) (N : ℝ)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  change |x ^ 2 - y ^ 2| ≤ (2 * (N : ℝ)) * |x - y|
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul,
    abs_of_nonneg (add_nonneg hx.1 hy.1)]
  have hsum : x + y ≤ 2 * (N : ℝ) := by linarith [hx.2, hy.2]
  nlinarith [abs_nonneg (x - y)]

@[expose] def exceptionalContinuumEnergies : Set ℝ :=
  {E | 0 ≤ E ∧ ¬ EventuallyGoodWave (Real.sqrt E)}

theorem exceptionalContinuumEnergies_subset_images :
    exceptionalContinuumEnergies ⊆
      ⋃ N : ℕ, (fun k : ℝ => k ^ 2) '' (exceptionalWaves ∩ Icc (0 : ℝ) (N : ℝ)) := by
  intro E hE
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt E)
  apply mem_iUnion.mpr
  refine ⟨N, Real.sqrt E, ⟨⟨Real.sqrt_nonneg E, hE.2⟩, ⟨Real.sqrt_nonneg E, hN.le⟩⟩, ?_⟩
  exact Real.sq_sqrt hE.1

theorem exceptionalContinuumEnergies_volume_zero : volume exceptionalContinuumEnergies = 0 := by
  apply measure_mono_null exceptionalContinuumEnergies_subset_images
  apply measure_iUnion_null
  intro N
  apply lipschitzOn_volume_image_zero ((square_lipschitzOn_nat_interval N).mono inter_subset_right)
  exact measure_mono_null inter_subset_left exceptionalWaves_volume_zero

/-- The actual continuum good-sine condition holds at almost every positive
energy, with wave number `sqrt E`. -/
theorem ae_eventually_continuum_energy_good :
    ∀ᵐ E : ℝ ∂volume, 0 ≤ E →
      ∀ᶠ j : ℕ in atTop, Real.sqrt (barrierHeight j) ≤
        |Real.sin ((period j : ℝ) * Real.sqrt E)| := by
  have hae : ∀ᵐ E : ℝ ∂volume, E ∉ exceptionalContinuumEnergies := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using exceptionalContinuumEnergies_volume_zero
  filter_upwards [hae] with E hE hband
  by_contra hbad
  exact hE ⟨hband, hbad⟩

end ACInstability.Background
