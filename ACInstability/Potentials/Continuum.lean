module

public import ACInstability.Potentials.Sites
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Topology.Order.Basic

/-! The actual continuum functions and their lattice samples. The formulas
extend to negative arguments by the zero value of `Nat.floor`; all claims
about the operators concern the restriction to the nonnegative half-line. -/

public section
noncomputable section

open Filter MeasureTheory Set

namespace ACInstability

/-- The actual piecewise constant background on the continuum half-line. -/
@[expose] def continuumBackground (x : ℝ) : ℝ := backgroundSite ⌊x⌋₊

/-- The actual piecewise constant monotone perturbation on the continuum half-line. -/
@[expose] def continuumPerturbation (x : ℝ) : ℝ := perturbationSite ⌊x⌋₊

/-- The paper's positive-indexed discrete background `v(n)=V(n-1)`. -/
@[expose] def discreteBackground (n : ℕ+) : ℝ := backgroundSite ((n : ℕ) - 1)

/-- The paper's positive-indexed discrete perturbation `w(n)=W(n-1)`. -/
@[expose] def discretePerturbation (n : ℕ+) : ℝ := perturbationSite ((n : ℕ) - 1)

theorem continuumBackground_measurable : Measurable continuumBackground :=
  (measurable_of_countable backgroundSite).comp Nat.measurable_floor

theorem continuumPerturbation_measurable : Measurable continuumPerturbation :=
  (measurable_of_countable perturbationSite).comp Nat.measurable_floor

theorem continuumBackground_nonneg (x : ℝ) : 0 ≤ continuumBackground x :=
  backgroundSite_nonneg _

theorem continuumPerturbation_nonneg (x : ℝ) : 0 ≤ continuumPerturbation x :=
  perturbationSite_nonneg _

theorem continuumBackground_le_eighth (x : ℝ) : continuumBackground x ≤ 1 / 8 :=
  backgroundSite_le_eighth _

theorem continuumPerturbation_le_first_height (x : ℝ) :
    continuumPerturbation x ≤ height 3 := perturbationSite_le_first_height _

theorem continuumPerturbation_antitone : Antitone continuumPerturbation :=
  fun _x _y hxy => perturbationSite_antitone (Nat.floor_mono hxy)

theorem floor_eq_on_unit_cell (n : ℕ) (x : ℝ)
    (hx : x ∈ Ico (n : ℝ) ((n : ℝ) + 1)) : ⌊x⌋₊ = n :=
  (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hx.1)).mpr hx

theorem continuumBackground_on_unit_cell (n : ℕ) (x : ℝ)
    (hx : x ∈ Ico (n : ℝ) ((n : ℝ) + 1)) :
    continuumBackground x = backgroundSite n := by
  rw [continuumBackground, floor_eq_on_unit_cell n x hx]

theorem continuumPerturbation_on_unit_cell (n : ℕ) (x : ℝ)
    (hx : x ∈ Ico (n : ℝ) ((n : ℝ) + 1)) :
    continuumPerturbation x = perturbationSite n := by
  rw [continuumPerturbation, floor_eq_on_unit_cell n x hx]

theorem discreteBackground_eq_sample (n : ℕ+) :
    discreteBackground n = continuumBackground ((n : ℝ) - 1) := by
  have hn : 1 ≤ (n : ℕ) := n.property
  have hcast : ((n : ℝ) - 1) = (((n : ℕ) - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  unfold discreteBackground continuumBackground
  rw [hcast, Nat.floor_natCast]

theorem discretePerturbation_eq_sample (n : ℕ+) :
    discretePerturbation n = continuumPerturbation ((n : ℝ) - 1) := by
  have hn : 1 ≤ (n : ℕ) := n.property
  have hcast : ((n : ℝ) - 1) = (((n : ℕ) - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  unfold discretePerturbation continuumPerturbation
  rw [hcast, Nat.floor_natCast]

theorem natFloor_tendsto_atTop : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n : ℝ)] with x hx
  exact (Nat.le_floor_iff ((Nat.cast_nonneg n).trans hx)).mpr hx

theorem continuumBackground_tendsto_zero : Tendsto continuumBackground atTop (nhds 0) :=
  backgroundSite_tendsto_zero.comp natFloor_tendsto_atTop

theorem continuumPerturbation_tendsto_zero : Tendsto continuumPerturbation atTop (nhds 0) :=
  perturbationSite_tendsto_zero.comp natFloor_tendsto_atTop

/-- Every function constant on these half-open unit cells is right continuous
at every nonnegative point; this fixes the boundary representatives exactly. -/
theorem unit_cell_lift_right_continuous (f : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    ContinuousWithinAt (fun y : ℝ => f ⌊y⌋₊) (Ici x) x := by
  have heq : (fun y : ℝ => f ⌊y⌋₊) =ᶠ[nhdsWithin x (Ici x)] (fun _ => f ⌊x⌋₊) := by
    filter_upwards [Ico_mem_nhdsGE (Nat.lt_floor_add_one x)] with y hy
    have hy0 : 0 ≤ y := hx.trans hy.1
    have hfloor : ⌊y⌋₊ = ⌊x⌋₊ := (Nat.floor_eq_iff hy0).mpr
      ⟨(Nat.floor_le hx).trans hy.1, hy.2⟩
    rw [hfloor]
  exact tendsto_const_nhds.congr' heq.symm

theorem continuumBackground_right_continuous (x : ℝ) (hx : 0 ≤ x) :
    ContinuousWithinAt continuumBackground (Ici x) x :=
  unit_cell_lift_right_continuous backgroundSite x hx

theorem continuumPerturbation_right_continuous (x : ℝ) (hx : 0 ≤ x) :
    ContinuousWithinAt continuumPerturbation (Ici x) x :=
  unit_cell_lift_right_continuous perturbationSite x hx

end ACInstability
