module

public import ACInstability.Potentials.Variation

/-! Standard total variation and the literal absolute-increment series for
the positive-index lattice perturbations used by the paper. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ENNReal
open Set Filter MeasureTheory
open eVariationOn

namespace ACInstability

theorem antitone_nonnegative_eVariationOn_Ici
    {α : Type*} [LinearOrder α] [Nonempty α]
    (a : α) (f : α→ℝ) (hf : Antitone f) (hnonneg : ∀ x, a≤x → 0≤f x)
    (hlim : Tendsto f atTop (nhds 0)) :
    eVariationOn f (Ici a)=ENNReal.ofReal (f a) := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨n,⟨u,hu,hus⟩⟩
    calc
      _ = ∑ i∈Finset.range n, ENNReal.ofReal (f (u i)-f (u (i+1))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [edist_dist,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hf (hu (Nat.le_succ i))))]
        congr 1
        ring
      _ = ENNReal.ofReal (∑ i∈Finset.range n, (f (u i)-f (u (i+1)))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        exact fun i _ => sub_nonneg.mpr (hf (hu (Nat.le_succ i)))
      _ = ENNReal.ofReal (f (u 0)-f (u n)) := by rw [sum_range_decreasing_increments]
      _ ≤ ENNReal.ofReal (f a) := by
        apply ENNReal.ofReal_le_ofReal
        have hfirst := hf (hus 0)
        have hlast := hnonneg (u n) (hus n)
        linarith
  · have hdist : Tendsto (fun x : α => edist (f a) (f x)) atTop
        (nhds (edist (f a) 0)) := tendsto_const_nhds.edist hlim
    have hle : edist (f a) 0≤eVariationOn f (Ici a) :=
      le_of_tendsto hdist (by
        filter_upwards [eventually_ge_atTop a] with x hx
        exact eVariationOn.edist_le f (show a∈Ici a from le_rfl) hx)
    simpa [edist_dist,Real.dist_eq,abs_of_nonneg (hnonneg a le_rfl)] using hle

theorem cappedDiscretePerturbation_nonneg (J : ℕ) (n : ℕ+) :
    0≤cappedDiscretePerturbation J n :=
  le_min (discretePerturbation_nonneg n) (height_nonneg _)

theorem cappedDiscretePerturbation_antitone (J : ℕ) : Antitone (cappedDiscretePerturbation J) :=
  fun _ _ hnm => min_le_min_right _ (discretePerturbation_antitone hnm)

theorem cappedPerturbationSite_tendsto_zero (J : ℕ) :
    Tendsto (cappedPerturbationSite J) atTop (nhds 0) := by
  change Tendsto (fun n : ℕ => min (perturbationSite n) (height (J+3))) atTop (nhds 0)
  have h := perturbationSite_tendsto_zero.min
    (tendsto_const_nhds (x := height (J+3)))
  simpa only [cappedPerturbationSite,min_eq_left (height_nonneg _)] using h

theorem cappedDiscretePerturbation_tendsto_zero (J : ℕ) :
    Tendsto (cappedDiscretePerturbation J) atTop (nhds 0) := by
  change Tendsto (fun n : ℕ+ => min (discretePerturbation n) (height (J+3))) atTop (nhds 0)
  have h := discretePerturbation_tendsto_zero.min
    (tendsto_const_nhds (x := height (J+3)))
  simpa only [cappedDiscretePerturbation,min_eq_left (height_nonneg _)] using h

theorem discretePerturbation_one : discretePerturbation 1=height 3 := by
  simp [discretePerturbation,perturbationSite_zero]

theorem cappedDiscretePerturbation_one (J : ℕ) : cappedDiscretePerturbation J 1=height (J+3) := by
  simpa only [cappedDiscretePerturbation,discretePerturbation_one] using
    min_eq_right (shifted_height_antitone (Nat.zero_le J))

theorem discretePerturbation_eVariationOn :
    eVariationOn discretePerturbation (univ : Set ℕ+)=ENNReal.ofReal (height 3) := by
  have h := antitone_nonnegative_eVariationOn_Ici (1:ℕ+) discretePerturbation
    discretePerturbation_antitone (fun n _ => discretePerturbation_nonneg n)
    discretePerturbation_tendsto_zero
  have hset : Ici (1:ℕ+)=univ := by ext n; simp
  simpa only [hset,discretePerturbation_one] using h

theorem cappedDiscretePerturbation_eVariationOn (J : ℕ) :
    eVariationOn (cappedDiscretePerturbation J) (univ : Set ℕ+)=
      ENNReal.ofReal (height (J+3)) := by
  have h := antitone_nonnegative_eVariationOn_Ici (1:ℕ+) (cappedDiscretePerturbation J)
    (cappedDiscretePerturbation_antitone J) (fun n _ => cappedDiscretePerturbation_nonneg J n)
    (cappedDiscretePerturbation_tendsto_zero J)
  have hset : Ici (1:ℕ+)=univ := by ext n; simp
  simpa only [hset,cappedDiscretePerturbation_one] using h

theorem cappedDiscretePerturbation_variation_tendsto_zero :
    Tendsto (fun J : ℕ => eVariationOn (cappedDiscretePerturbation J) (univ : Set ℕ+))
      atTop (nhds 0) := by
  simp_rw [cappedDiscretePerturbation_eVariationOn]
  simpa only [ENNReal.ofReal_zero,Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto 0).comp shifted_height_tendsto_zero

theorem antitone_hasSum_absolute_increments (a : ℕ→ℝ) (ha : Antitone a)
    (hlim : Tendsto a atTop (nhds 0)) : HasSum (fun n : ℕ => |a (n+1)-a n|) (a 0) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => abs_nonneg _) _).mpr
  have hpartial (N : ℕ) : (∑ n∈Finset.range N, |a (n+1)-a n|)=a 0-a N := by
    calc
      _ = ∑ n∈Finset.range N, (a n-a (n+1)) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [abs_of_nonpos (sub_nonpos.mpr (ha (Nat.le_succ n)))]
        ring
      _ = _ := sum_range_decreasing_increments a N
  simp_rw [hpartial]
  simpa only [sub_zero] using tendsto_const_nhds.sub hlim

theorem discretePerturbation_absolute_increment_sum :
    (∑' n : ℕ+, |discretePerturbation (n+1)-discretePerturbation n|)=height 3 := by
  have h := antitone_hasSum_absolute_increments perturbationSite perturbationSite_antitone
    perturbationSite_tendsto_zero
  have h' := Equiv.pnatEquivNat.hasSum_iff.mpr h
  have hshape : (fun n : ℕ+ => |perturbationSite (Equiv.pnatEquivNat n+1)-
      perturbationSite (Equiv.pnatEquivNat n)|) =
      (fun n : ℕ+ => |discretePerturbation (n+1)-discretePerturbation n|) := by
    funext n
    simp [Equiv.pnatEquivNat,discretePerturbation,PNat.natPred,Nat.sub_add_cancel n.pos]
  change HasSum (fun n : ℕ+ => |perturbationSite (Equiv.pnatEquivNat n+1)-
    perturbationSite (Equiv.pnatEquivNat n)|) (perturbationSite 0) at h'
  rw [hshape,perturbationSite_zero] at h'
  exact h'.tsum_eq

theorem cappedDiscretePerturbation_absolute_increment_sum (J : ℕ) :
    (∑' n : ℕ+, |cappedDiscretePerturbation J (n+1)-cappedDiscretePerturbation J n|)=height (J+3) := by
  have h := antitone_hasSum_absolute_increments (cappedPerturbationSite J)
    (cappedPerturbationSite_antitone J) (cappedPerturbationSite_tendsto_zero J)
  have h' := Equiv.pnatEquivNat.hasSum_iff.mpr h
  have hshape : (fun n : ℕ+ => |cappedPerturbationSite J (Equiv.pnatEquivNat n+1)-
      cappedPerturbationSite J (Equiv.pnatEquivNat n)|) =
      (fun n : ℕ+ => |cappedDiscretePerturbation J (n+1)-cappedDiscretePerturbation J n|) := by
    funext n
    simp [Equiv.pnatEquivNat,cappedPerturbationSite,cappedDiscretePerturbation,
      discretePerturbation,PNat.natPred,Nat.sub_add_cancel n.pos]
  change HasSum (fun n : ℕ+ => |cappedPerturbationSite J (Equiv.pnatEquivNat n+1)-
    cappedPerturbationSite J (Equiv.pnatEquivNat n)|) (cappedPerturbationSite J 0) at h'
  rw [hshape,cappedPerturbationSite_zero] at h'
  exact h'.tsum_eq

end ACInstability
