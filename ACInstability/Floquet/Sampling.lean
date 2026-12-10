module
public import ACInstability.Floquet.Bilateral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-! Genuine square-summable sampling bounds from disjoint whole-line cells.
Only ordinary integrability and explicit pointwise cell estimates are used;
no spectral or transfer assertion is supplied as a hidden input. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace ACInstability.Floquet

def periodCell (q : ℝ) (k : ℤ) : Set ℝ := Ioc ((k:ℝ)*q) (((k:ℝ)+1)*q)

theorem periodCell_measurable (q : ℝ) (k : ℤ) : MeasurableSet (periodCell q k) := measurableSet_Ioc

theorem periodCell_pairwiseDisjoint (q : ℝ) (hq : 0<q) :
    Pairwise (fun i j : ℤ => Disjoint (periodCell q i) (periodCell q j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  change (i:ℝ)*q<x ∧ x≤((i:ℝ)+1)*q at hx
  change (j:ℝ)*q<x ∧ x≤((j:ℝ)+1)*q at hy
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hstep : (i:ℝ)+1≤j := by exact_mod_cast (show i+1≤j from by omega)
    nlinarith
  · have hstep : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i from by omega)
    nlinarith

theorem periodCell_iUnion (q : ℝ) (hq : 0<q) : (⋃ k : ℤ,periodCell q k)=univ := by
  apply Set.eq_univ_of_forall
  intro x
  let k : ℤ := Int.ceil (x/q)-1
  have hk : (k:ℝ)=(Int.ceil (x/q):ℝ)-1 := by dsimp [k]; norm_cast
  have hleft : (k:ℝ)*q<x := by
    apply (lt_div_iff₀ hq).mp
    rw [hk]
    linarith [Int.ceil_lt_add_one (x/q)]
  have hright : x≤((k:ℝ)+1)*q := by
    apply (div_le_iff₀ hq).mp
    rw [hk]
    linarith [Int.le_ceil (x/q)]
  exact mem_iUnion.mpr ⟨k,hleft,hright⟩

theorem sum_cell_integral_le (q : ℝ) (hq : 0<q) (R : ℝ → ℝ)
    (hRi : Integrable R volume) (hR : ∀ x,0≤R x) (s : Finset ℤ) :
    (∑ k∈s,∫ x in periodCell q k,R x)≤(∫ x,R x) := by
  have hd : Set.PairwiseDisjoint (s:Set ℤ) (periodCell q) :=
    fun i hi j hj hij => periodCell_pairwiseDisjoint q hq hij
  rw [← integral_biUnion_finset s (fun k _ => periodCell_measurable q k) hd
    (fun k _ => hRi.integrableOn)]
  exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hR) hRi

theorem cell_integrals_summable (q : ℝ) (hq : 0<q) (R : ℝ → ℝ)
    (hRi : Integrable R volume) : Summable (fun k : ℤ => ∫ x in periodCell q k,R x) := by
  exact (hasSum_integral_iUnion (fun k => periodCell_measurable q k)
    (periodCell_pairwiseDisjoint q hq) hRi.integrableOn).summable

theorem tsum_cell_integral_eq (q : ℝ) (hq : 0<q) (R : ℝ → ℝ)
    (hRi : Integrable R volume) : (∑' k : ℤ,∫ x in periodCell q k,R x)=∫ x,R x := by
  have h := integral_iUnion (fun k => periodCell_measurable q k)
    (periodCell_pairwiseDisjoint q hq) hRi.integrableOn
  rw [periodCell_iUnion q hq,setIntegral_univ] at h
  exact h.symm

theorem mem_l2_of_finite_square_sum_bound (g : ℤ → ℂ) (C : ℝ)
    (h : ∀ s : Finset ℤ,∑ k∈s,‖g k‖^2≤C) : Memℓp g 2 := by
  apply memℓp_gen' (C:=C)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h

theorem l2_norm_le_of_finite_square_sum_bound (g : Lattice) (B : ℝ) (hB : 0≤B)
    (h : ∀ s : Finset ℤ,∑ k∈s,‖g k‖^2≤B^2) : ‖g‖≤B := by
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0<(2:ℝ≥0∞).toReal) hB
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h

theorem l2_norm_sq_eq_tsum (g : Lattice) : ‖g‖^2=∑' k : ℤ,‖g k‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) g

theorem l2_norm_sq_summable (g : Lattice) : Summable (fun k : ℤ => ‖g k‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    ((lp.memℓp g).summable (by norm_num : 0<(2:ℝ≥0∞).toReal))

theorem cell_sampling_mem_l2 (q : ℝ) (hq : 0<q) (R : ℝ → ℝ)
    (hRi : Integrable R volume) (hR : ∀ x,0≤R x)
    (g : ℤ → ℂ) (C : ℝ) (hC : 0≤C)
    (hcell : ∀ k : ℤ,‖g k‖^2≤C*(∫ x in periodCell q k,R x)) : Memℓp g 2 := by
  apply mem_l2_of_finite_square_sum_bound g (C*(∫ x,R x))
  intro s
  calc
    _≤∑ k∈s,C*(∫ x in periodCell q k,R x) := Finset.sum_le_sum (fun k _ => hcell k)
    _=C*(∑ k∈s,∫ x in periodCell q k,R x) := (Finset.mul_sum _ _ _).symm
    _≤_ := mul_le_mul_of_nonneg_left (sum_cell_integral_le q hq R hRi hR s) hC

end ACInstability.Floquet
