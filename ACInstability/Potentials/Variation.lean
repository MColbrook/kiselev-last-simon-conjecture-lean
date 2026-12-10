module

public import ACInstability.Potentials.Caps
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! The standard total variations of the actual monotone perturbations. -/

public section
noncomputable section

open scoped BigOperators ENNReal
open Set Filter MeasureTheory
open eVariationOn

namespace ACInstability

theorem sum_range_decreasing_increments (a : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (a i - a (i + 1))) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The standard total variation of a nonnegative decreasing function tending
to zero is its initial value. This applies to actual sequences and functions. -/
theorem antitone_nonnegative_eVariationOn_Ici_zero
    {α : Type*} [LinearOrder α] [Zero α] [NoMaxOrder α]
    (f : α → ℝ) (hf : Antitone f) (hnonneg : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hlim : Tendsto f atTop (nhds 0)) :
    eVariationOn f (Ici (0 : α)) = ENNReal.ofReal (f 0) := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨n, ⟨u, hu, hus⟩⟩
    calc
      _ = ∑ i ∈ Finset.range n, ENNReal.ofReal (f (u i) - f (u (i + 1))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [edist_dist, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr (hf (hu (Nat.le_succ i))))]
        congr 1
        ring
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (f (u i) - f (u (i + 1)))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        exact fun i _ => sub_nonneg.mpr (hf (hu (Nat.le_succ i)))
      _ = ENNReal.ofReal (f (u 0) - f (u n)) := by
        rw [sum_range_decreasing_increments]
      _ ≤ ENNReal.ofReal (f 0) := by
        apply ENNReal.ofReal_le_ofReal
        have hfirst := hf (hus 0)
        have hlast := hnonneg (u n) (hus n)
        linarith
  · have hdist : Tendsto (fun x : α => edist (f 0) (f x)) atTop
        (nhds (edist (f 0) 0)) := tendsto_const_nhds.edist hlim
    have hle : edist (f 0) 0 ≤ eVariationOn f (Ici (0 : α)) :=
      le_of_tendsto hdist (by
        filter_upwards [eventually_ge_atTop (0 : α)] with x hx
        exact eVariationOn.edist_le f (show (0 : α) ∈ Ici 0 from le_rfl) hx)
    simpa [edist_dist, Real.dist_eq, abs_of_nonneg (hnonneg 0 le_rfl)] using hle

theorem perturbationSite_eVariationOn :
    eVariationOn perturbationSite (Set.univ : Set ℕ) = ENNReal.ofReal (height 3) := by
  have h := antitone_nonnegative_eVariationOn_Ici_zero perturbationSite
    perturbationSite_antitone (fun n _ => perturbationSite_nonneg n) perturbationSite_tendsto_zero
  simpa [perturbationSite_zero] using h

theorem continuumPerturbation_eVariationOn_closed :
    eVariationOn continuumPerturbation (Ici (0 : ℝ)) = ENNReal.ofReal (height 3) := by
  have h := antitone_nonnegative_eVariationOn_Ici_zero continuumPerturbation
    continuumPerturbation_antitone (fun x _ => continuumPerturbation_nonneg x)
    continuumPerturbation_tendsto_zero
  simpa [continuumPerturbation, perturbationSite_zero] using h

theorem continuumPerturbation_eVariationOn :
    eVariationOn continuumPerturbation (Ioi (0 : ℝ)) = ENNReal.ofReal (height 3) := by
  have hne : (nhdsWithin (0 : ℝ) (univ ∩ Ioi 0)).NeBot := by
    simpa using (inferInstance : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot)
  have hcont : ContinuousWithinAt continuumPerturbation (univ ∩ Ici (0 : ℝ)) 0 := by
    simpa using continuumPerturbation_right_continuous 0 le_rfl
  have heq := eVariationOn_inter_Ioi_eq_inter_Ici_of_continuousWithinAt hne hcont
  simp only [univ_inter] at heq
  exact heq.trans continuumPerturbation_eVariationOn_closed

theorem cappedContinuumPerturbation_right_continuous (J : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ContinuousWithinAt (cappedContinuumPerturbation J) (Ici x) x :=
  (continuumPerturbation_right_continuous x hx).min continuousWithinAt_const

theorem cappedContinuumPerturbation_eVariationOn_closed (J : ℕ) :
    eVariationOn (cappedContinuumPerturbation J) (Ici (0 : ℝ)) =
      ENNReal.ofReal (height (J + 3)) := by
  have h := antitone_nonnegative_eVariationOn_Ici_zero (cappedContinuumPerturbation J)
    (cappedContinuumPerturbation_antitone J)
    (fun x _ => cappedContinuumPerturbation_nonneg J x)
    (cappedContinuumPerturbation_tendsto_zero J)
  simpa only [cappedContinuumPerturbation_zero] using h

theorem cappedContinuumPerturbation_eVariationOn (J : ℕ) :
    eVariationOn (cappedContinuumPerturbation J) (Ioi (0 : ℝ)) =
      ENNReal.ofReal (height (J + 3)) := by
  have hne : (nhdsWithin (0 : ℝ) (univ ∩ Ioi 0)).NeBot := by
    simpa using (inferInstance : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot)
  have hcont : ContinuousWithinAt (cappedContinuumPerturbation J) (univ ∩ Ici (0 : ℝ)) 0 := by
    simpa using cappedContinuumPerturbation_right_continuous J 0 le_rfl
  have heq := eVariationOn_inter_Ioi_eq_inter_Ici_of_continuousWithinAt hne hcont
  simp only [univ_inter] at heq
  exact heq.trans (cappedContinuumPerturbation_eVariationOn_closed J)

theorem cappedContinuumPerturbation_variation_tendsto_zero :
    Tendsto (fun J : ℕ => eVariationOn (cappedContinuumPerturbation J) (Ioi (0 : ℝ)))
      atTop (nhds 0) := by
  simp_rw [cappedContinuumPerturbation_eVariationOn]
  have h : Tendsto (fun J : ℕ => ENNReal.ofReal (height (J + 3))) atTop
      (nhds (ENNReal.ofReal (0 : ℝ))) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp shifted_height_tendsto_zero
  simpa only [ENNReal.ofReal_zero] using h

end ACInstability
