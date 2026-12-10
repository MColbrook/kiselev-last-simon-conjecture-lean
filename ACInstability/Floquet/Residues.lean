module
public import ACInstability.Floquet.Bilateral
public import ACInstability.Floquet.Periodic
public import Mathlib.Tactic.Ring

/-! Bounded residue projections and the genuine forced transfer recurrence
for the two-sided periodic Jacobi operator. No spectral premise occurs. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal BoundedContinuousFunction BigOperators
namespace ACInstability.Floquet

def residueWeight (q r : ℕ) : ℤ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => if n%(q:ℤ)=(r:ℤ) then (1:ℝ) else 0) 1
    (fun n => by split_ifs <;> norm_num)

def residueProjection (q r : ℕ) : Lattice →L[ℂ] Lattice := potentialOperator (residueWeight q r)

theorem residueProjection_coordinate (q r : ℕ) (u : Lattice) (n : ℤ) :
    residueProjection q r u n=if n%(q:ℤ)=(r:ℤ) then u n else 0 := by
  change (((if n%(q:ℤ)=(r:ℤ) then (1:ℝ) else 0):ℝ):ℂ)*u n=_
  split_ifs <;> simp

theorem residueProjection_partition (q : ℕ) (hq : 0<q) :
    ∑ r∈Finset.range q,residueProjection q r=1 := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  simp only [ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply,residueProjection_coordinate,
    ContinuousLinearMap.one_apply]
  let r := (n%(q:ℤ)).toNat
  have hn0 : 0≤n%(q:ℤ) := Int.emod_nonneg n (by omega)
  have hnq : n%(q:ℤ)<q := Int.emod_lt_of_pos n (by omega)
  have hr : (r:ℤ)=n%(q:ℤ) := Int.toNat_of_nonneg hn0
  have hrq : r<q := by omega
  rw [Finset.sum_eq_single r]
  · simp [hr]
  · intro j hj hjr
    have hne : n%(q:ℤ)≠(j:ℤ) := by omega
    simp [hne]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr hrq)).elim

theorem residueProjection_translate_period (q r : ℕ) :
    residueProjection q r*translate (-(q:ℤ))=translate (-(q:ℤ))*residueProjection q r := by
  ext u n
  change residueProjection q r (translate (-(q:ℤ)) u) n=
    translate (-(q:ℤ)) (residueProjection q r u) n
  simp [residueProjection_coordinate,translate_coordinate,Int.add_emod]

def stateSlice (q r : ℕ) (j : ℤ) : Lattice →L[ℂ] Lattice :=
  residueProjection q r*translate (-j)

theorem stateSlice_coordinate (q r : ℕ) (j : ℤ) (u : Lattice) (n : ℤ) :
    stateSlice q r j u n=if n%(q:ℤ)=(r:ℤ) then u (n+j) else 0 := by
  change residueProjection q r (translate (-j) u) n=_
  simp [residueProjection_coordinate,translate_coordinate]

theorem stateSlice_zero (q r : ℕ) : stateSlice q r 0=residueProjection q r := by
  rw [stateSlice,neg_zero,translate_zero,mul_one]

theorem stateSlice_period (q r : ℕ) (j : ℤ) :
    stateSlice q r (j+(q:ℤ))=translate (-(q:ℤ))*stateSlice q r j := by
  ext u n
  change stateSlice q r (j+(q:ℤ)) u n=translate (-(q:ℤ)) (stateSlice q r j u) n
  simp [stateSlice_coordinate,translate_coordinate,Int.add_emod,add_assoc,add_comm,add_left_comm]

theorem stateSlice_forced_recurrence (q r : ℕ) (l E : ℝ) (j : ℤ) (u : Lattice) :
    stateSlice q r (j+1) u=
      (E-periodicBarrierSite q l ((r:ℤ)+j)) •stateSlice q r j u-
        stateSlice q r (j-1) u+
        stateSlice q r j (wholeJacobi (periodicBarrier q l) u-(E:ℂ) •u) := by
  apply lp.ext
  funext n
  by_cases hn : n%(q:ℤ)=(r:ℤ)
  · have hr : (r:ℤ)%(q:ℤ)=(r:ℤ) := by rw [← hn,Int.emod_emod]
    have hv : periodicBarrierSite q l (n+j)=periodicBarrierSite q l ((r:ℤ)+j) := by
      simp [periodicBarrierSite,Int.add_emod,hn,hr]
    simp only [lp.coeFn_add,lp.coeFn_sub,lp.coeFn_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      stateSlice_coordinate,hn,ite_true,wholeJacobi_coordinate,periodicBarrier_apply,
      hv,Complex.real_smul,Complex.ofReal_sub,smul_eq_mul]
    simp only [add_assoc,sub_eq_add_neg]
    ring
  · simp [stateSlice_coordinate,hn]

theorem stateSlice_nat_forcing_error (q r : ℕ) (l E : ℝ) (n : ℕ) (u : Lattice) :
    stateSlice q r ((n+1:ℕ):ℤ) u-
      ((E-periodicBarrierSite q l ((r+n:ℕ):ℤ)) •stateSlice q r (n:ℤ) u-
        stateSlice q r ((n:ℤ)-1) u)=
      stateSlice q r (n:ℤ) (wholeJacobi (periodicBarrier q l) u-(E:ℂ) •u) := by
  have h := stateSlice_forced_recurrence q r l E (n:ℤ) u
  simp only [Nat.cast_add,Nat.cast_one]
  rw [h]
  abel

theorem stateSlice_q (q r : ℕ) (u : Lattice) :
    stateSlice q r (q:ℤ) u=translate (-(q:ℤ)) (residueProjection q r u) := by
  have h := congrArg (fun L : Lattice →L[ℂ] Lattice => L u) (stateSlice_period q r 0)
  simpa only [zero_add,stateSlice_zero,mul_apply_eq_comp] using h

theorem stateSlice_q_sub_one (q r : ℕ) (u : Lattice) :
    stateSlice q r ((q:ℤ)-1) u=translate (-(q:ℤ)) (stateSlice q r (-1) u) := by
  have h := congrArg (fun L : Lattice →L[ℂ] Lattice => L u) (stateSlice_period q r (-1))
  have heq : (-1:ℤ)+(q:ℤ)=(q:ℤ)-1 := by omega
  simpa only [heq,mul_apply_eq_comp] using h

end ACInstability.Floquet
