module

public import ACInstability.Potentials.BlockCosts
public import ACInstability.Potentials.Variation

/-! Literal block integrals and masses, and the total variations of the
paper's positive-index discrete perturbations and their caps. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ENNReal
open Set Filter MeasureTheory

namespace ACInstability

theorem finite_unit_cells_union (a n : ℕ) :
    (⋃ i∈Finset.range n, Ico ((a+i:ℕ):ℝ) (((a+i:ℕ):ℝ)+1)) =
      Ico (a:ℝ) ((a+n:ℕ):ℝ) := by
  ext x
  simp only [mem_iUnion,mem_Ico]
  constructor
  · rintro ⟨i,hi,hx⟩
    have hi' : i<n := Finset.mem_range.mp hi
    have hlow : (a:ℝ)≤((a+i:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right a i
    have hupp : ((a+i:ℕ):ℝ)+1≤((a+n:ℕ):ℝ) := by exact_mod_cast (show a+i+1≤a+n by omega)
    exact ⟨hlow.trans hx.1,hx.2.trans_le hupp⟩
  · intro hx
    have hx0 : 0≤x := (Nat.cast_nonneg a).trans hx.1
    have ha : a≤Nat.floor x := (Nat.le_floor_iff hx0).mpr hx.1
    have hf : Nat.floor x<a+n := by
      exact_mod_cast (Nat.floor_le hx0).trans_lt hx.2
    let i := Nat.floor x-a
    have hi : i<n := by dsimp [i]; omega
    have heq : a+i=Nat.floor x := by dsimp [i]; omega
    exact ⟨i,Finset.mem_range.mpr hi,by simpa only [heq] using
      (show (Nat.floor x:ℝ)≤x ∧ x<(Nat.floor x:ℝ)+1 from
        ⟨Nat.floor_le hx0,Nat.lt_floor_add_one x⟩)⟩

theorem unit_lift_integrableOn_finite_interval (f : ℕ→ℝ) (a n : ℕ) :
    IntegrableOn (fun x : ℝ => f (Nat.floor x)) (Ico (a:ℝ) ((a+n:ℕ):ℝ)) := by
  rw [←finite_unit_cells_union]
  exact integrableOn_finset_iUnion.mpr fun i _ => unit_lift_integrableOn_cell f (a+i)

theorem unit_lift_integral_finite_interval (f : ℕ→ℝ) (a n : ℕ) :
    (∫ x : ℝ in Ico (a:ℝ) ((a+n:ℕ):ℝ), f (Nat.floor x)) =
      ∑ i∈Finset.range n, f (a+i) := by
  rw [←finite_unit_cells_union]
  have hd : Set.Pairwise (↑(Finset.range n))
      (fun i j => Disjoint (Ico ((a+i:ℕ):ℝ) (((a+i:ℕ):ℝ)+1))
        (Ico ((a+j:ℕ):ℝ) (((a+j:ℕ):ℝ)+1))) := by
    intro i hi j hj hij
    exact unit_cells_pairwise_disjoint (fun heq => hij (Nat.add_left_cancel heq))
  rw [integral_biUnion_finset (Finset.range n) (fun i _ => measurableSet_Ico) hd
    (fun i _ => unit_lift_integrableOn_cell f (a+i))]
  simp_rw [unit_lift_integral_cell]

theorem sum_repeated_cells (f : ℕ→ℝ) (m L : ℕ) (hL : 0<L) :
    (∑ r∈Finset.range (m*L), f (r/L)) = (L:ℝ)*(∑ s∈Finset.range m, f s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]
    have hlast : (∑ r∈Finset.range L, f ((m*L+r)/L))=(L:ℝ)*f m := by
      calc
        _ = ∑ r∈Finset.range L, f m := by
          apply Finset.sum_congr rfl
          intro r hr
          have hquot : (m*L+r)/L=m := by
            rw [Nat.mul_comm m L,Nat.mul_add_div hL,Nat.div_eq_of_lt (Finset.mem_range.mp hr),Nat.add_zero]
          rw [hquot]
        _ = _ := by simp
    rw [hlast]
    ring

theorem sum_reversed_step_indices (m : ℕ) :
    (∑ s∈Finset.range m, ((m-s:ℕ):ℝ))=(m:ℝ)*(m+1)/2 := by
  have hsum : (∑ s∈Finset.range m, ((m-s:ℕ):ℝ)) =
      ∑ s∈Finset.range m, ((s:ℝ)+1) := by
    rw [←Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro s hs
    have hs' : s<m := Finset.mem_range.mp hs
    have heq : m-(m-1-s)=s+1 := by omega
    simp only [heq,Nat.cast_add,Nat.cast_one]
  rw [hsum,sum_step_indices]

theorem perturbation_block_mass_exact (t : ℕ) :
    (∑ r∈Finset.range (blockLength t), perturbationSite (blockStart t+r)) =
      ((t+3:ℕ):ℝ)*stepCount (t+3)*(stepCount (t+3)+1)/2 := by
  calc
    _ = ∑ r∈Finset.range (stepCount (t+3)*stepLength (t+3)),
        ((stepCount (t+3)-r/stepLength (t+3):ℕ):ℝ)*stepDrop (t+3) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact perturbationSite_at_offset t r (Finset.mem_range.mp hr)
    _ = (stepLength (t+3):ℝ)*
        (∑ s∈Finset.range (stepCount (t+3)), ((stepCount (t+3)-s:ℕ):ℝ)*stepDrop (t+3)) :=
      sum_repeated_cells
        (fun s : ℕ => ((stepCount (t+3)-s:ℕ):ℝ)*stepDrop (t+3))
        (stepCount (t+3)) (stepLength (t+3)) (stepLength_pos _)
    _ = (stepLength (t+3):ℝ)*
        ((stepCount (t+3):ℝ)*(stepCount (t+3)+1)/2*stepDrop (t+3)) := by
      rw [←Finset.sum_mul,sum_reversed_step_indices]
    _ = _ := by
      rw [←stepLength_mul_stepDrop (t+3)]
      ring

theorem continuumPerturbation_block_integral (t : ℕ) :
    (∫ x : ℝ in Ico (blockStart t:ℝ) (blockStart (t+1):ℝ), continuumPerturbation x) =
      ((t+3:ℕ):ℝ)*stepCount (t+3)*(stepCount (t+3)+1)/2 := by
  rw [blockStart_succ]
  exact (unit_lift_integral_finite_interval perturbationSite (blockStart t) (blockLength t)).trans
    (perturbation_block_mass_exact t)

theorem continuumBackground_block_squared_integral (t : ℕ) :
    (∫ x : ℝ in Ico (blockStart t:ℝ) (blockStart (t+1):ℝ), continuumBackground x^2) =
      (4:ℝ)^(t+3) := by
  rw [blockStart_succ]
  exact (unit_lift_integral_finite_interval (fun n => backgroundSite n^2) (blockStart t) (blockLength t)).trans
    (background_block_squared_sum t)

end ACInstability
