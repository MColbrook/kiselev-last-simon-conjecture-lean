module

public import ACInstability.Potentials.Continuum
public import ACInstability.Potentials.PowerSeries
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Actual half-line Lebesgue integrability, obtained by partitioning into the
literal half-open unit cells. No integral is replaced by a formal cost symbol. -/

public section
noncomputable section

open scoped BigOperators
open MeasureTheory Set Filter

namespace ACInstability

theorem unit_cells_union : (⋃ n : ℕ, Ico (n : ℝ) ((n : ℝ) + 1)) = Ici (0 : ℝ) := by
  ext x
  simp only [mem_iUnion, mem_Ico, mem_Ici]
  constructor
  · rintro ⟨n, hn, _⟩
    exact (Nat.cast_nonneg n).trans hn
  · intro hx
    exact ⟨⌊x⌋₊, Nat.floor_le hx, Nat.lt_floor_add_one x⟩

theorem unit_cells_pairwise_disjoint :
    Pairwise (fun n m : ℕ => Disjoint (Ico (n : ℝ) ((n : ℝ) + 1))
      (Ico (m : ℝ) ((m : ℝ) + 1))) := by
  intro n m hne
  apply Set.disjoint_left.mpr
  intro x hxn hxm
  rcases lt_or_gt_of_ne hne with h | h
  · have hnm : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr h
    linarith [hxn.2, hxm.1]
  · have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr h
    linarith [hxm.2, hxn.1]

theorem unit_lift_ae_eq (f : ℕ → ℝ) (n : ℕ) :
    (fun x : ℝ => f ⌊x⌋₊) =ᵐ[volume.restrict (Ico (n : ℝ) ((n : ℝ) + 1))]
      (fun _ => f n) := by
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [floor_eq_on_unit_cell n x hx]

theorem unit_lift_integrableOn_cell (f : ℕ → ℝ) (n : ℕ) :
    IntegrableOn (fun x : ℝ => f ⌊x⌋₊) (Ico (n : ℝ) ((n : ℝ) + 1)) := by
  apply (integrable_congr (unit_lift_ae_eq f n)).mpr
  exact integrableOn_const (by simp [Real.volume_Ico])

theorem unit_lift_integral_cell (f : ℕ → ℝ) (n : ℕ) :
    (∫ x : ℝ in Ico (n : ℝ) ((n : ℝ) + 1), f ⌊x⌋₊) = f n := by
  rw [integral_congr_ae (unit_lift_ae_eq f n)]
  simp [integral_const, smul_eq_mul]

/-- Absolute summability of actual cell values is equivalent to Lebesgue
integrability of the corresponding actual function on the half-line. -/
theorem integrableOn_unit_lift_iff (f : ℕ → ℝ) :
    IntegrableOn (fun x : ℝ => f ⌊x⌋₊) (Ici (0 : ℝ)) ↔
      Summable (fun n : ℕ => ‖f n‖) := by
  constructor
  · intro hi
    have hi' : IntegrableOn (fun x : ℝ => ‖f ⌊x⌋₊‖)
        (⋃ n : ℕ, Ico (n : ℝ) ((n : ℝ) + 1)) := by
      rw [unit_cells_union]
      exact hi.norm
    have hs := (hasSum_integral_iUnion (fun _ => measurableSet_Ico)
      unit_cells_pairwise_disjoint hi').summable
    convert hs using 1
    ext n
    exact (unit_lift_integral_cell (fun k => ‖f k‖) n).symm
  · intro hs
    have hi : ∀ n : ℕ, IntegrableOn (fun x : ℝ => f ⌊x⌋₊)
        (Ico (n : ℝ) ((n : ℝ) + 1)) := unit_lift_integrableOn_cell f
    have hs' : Summable (fun n : ℕ =>
        ∫ x : ℝ in Ico (n : ℝ) ((n : ℝ) + 1), ‖f ⌊x⌋₊‖) := by
      convert hs using 1
      ext n
      exact unit_lift_integral_cell (fun k => ‖f k‖) n
    have h := integrableOn_iUnion_of_summable_integral_norm hi hs'
    rwa [unit_cells_union] at h

/-- The actual continuum perturbation has an integrable `p`th power on
`[0,∞)` for every real `p>1`, exactly as in the paper. -/
theorem continuumPerturbation_rpow_integrableOn (p : ℝ) (hp : 1 < p) :
    IntegrableOn (fun x : ℝ => continuumPerturbation x ^ p) (Ici (0 : ℝ)) := by
  change IntegrableOn (fun x : ℝ => (perturbationSite ⌊x⌋₊) ^ p) (Ici (0 : ℝ))
  apply (integrableOn_unit_lift_iff (fun n => perturbationSite n ^ p)).mpr
  convert perturbationSite_rpow_summable p hp using 1
  ext n
  exact Real.norm_of_nonneg (Real.rpow_nonneg (perturbationSite_nonneg n) p)

theorem continuumPerturbation_rpow_integrableOn_open (p : ℝ) (hp : 1 < p) :
    IntegrableOn (fun x : ℝ => continuumPerturbation x ^ p) (Ioi (0 : ℝ)) :=
  (continuumPerturbation_rpow_integrableOn p hp).mono_set Ioi_subset_Ici_self

/-- The actual nonnegative continuum perturbation is not integrable. -/
theorem continuumPerturbation_not_integrableOn :
    ¬ IntegrableOn continuumPerturbation (Ici (0 : ℝ)) := by
  intro hi
  have hs := (integrableOn_unit_lift_iff perturbationSite).mp hi
  apply perturbationSite_not_summable
  convert hs using 1
  ext n
  exact (Real.norm_of_nonneg (perturbationSite_nonneg n)).symm

theorem continuumPerturbation_not_integrableOn_open :
    ¬ IntegrableOn continuumPerturbation (Ioi (0 : ℝ)) := by
  intro hi
  apply continuumPerturbation_not_integrableOn
  exact (integrableOn_Ici_iff_integrableOn_Ioi (f := continuumPerturbation) (b := (0 : ℝ))).mpr hi

end ACInstability
