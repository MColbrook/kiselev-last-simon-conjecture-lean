module
public import ACInstability.Transfers.Recurrence
public import ACInstability.Transfers.DiscreteCell
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Lean.Elab.Tactic.Omega

/-! The literal two-sided periodic last-site barrier: `q-1` zero sites
followed by one site of height `l`. Site zero is the first site of a cell. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BoundedContinuousFunction Matrix Matrix.Norms.L2Operator
namespace ACInstability.Floquet

def periodicBarrierSite (q : ℕ) (l : ℝ) (n : ℤ) : ℝ :=
  if n%(q:ℤ)=(q:ℤ)-1 then l else 0

theorem periodicBarrierSite_abs_le (q : ℕ) (l : ℝ) (n : ℤ) :
    |periodicBarrierSite q l n|≤|l| := by
  unfold periodicBarrierSite
  split_ifs <;> simp [abs_nonneg]

def periodicBarrier (q : ℕ) (l : ℝ) : ℤ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (periodicBarrierSite q l) |l|
    (fun n => by simpa only [Real.norm_eq_abs] using periodicBarrierSite_abs_le q l n)

@[simp] theorem periodicBarrier_apply (q : ℕ) (l : ℝ) (n : ℤ) :
    periodicBarrier q l n=periodicBarrierSite q l n := rfl

theorem periodicBarrierSite_add_period (q : ℕ) (l : ℝ) (n : ℤ) :
    periodicBarrierSite q l (n+(q:ℤ))=periodicBarrierSite q l n := by
  simp [periodicBarrierSite,Int.add_emod]

theorem periodicBarrierSite_add_mul_period (q : ℕ) (l : ℝ) (n k : ℤ) :
    periodicBarrierSite q l (n+k*(q:ℤ))=periodicBarrierSite q l n := by
  simp [periodicBarrierSite,Int.add_emod,Int.mul_emod]

theorem periodicBarrierSite_nat_add_period (q : ℕ) (l : ℝ) (n : ℕ) :
    periodicBarrierSite q l ((n+q:ℕ):ℤ)=periodicBarrierSite q l n := by
  simpa only [Nat.cast_add] using periodicBarrierSite_add_period q l n

theorem periodicBarrierSite_free (q : ℕ) (l : ℝ) (n : ℕ) (hn : n<q-1) :
    periodicBarrierSite q l n=0 := by
  have hq : (0:ℤ)<q := by omega
  have hmod : (n:ℤ)%(q:ℤ)=n := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [periodicBarrierSite,hmod]
  split_ifs with h
  · omega
  · rfl

theorem periodicBarrierSite_last (q : ℕ) (hq : 1≤q) (l : ℝ) :
    periodicBarrierSite q l ((q-1:ℕ):ℤ)=l := by
  have hmod : ((q-1:ℕ):ℤ)%(q:ℤ)=((q-1:ℕ):ℤ) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  simp only [periodicBarrierSite,hmod]
  rw [if_pos (by omega)]

theorem periodicTransfer_free_prefix (q : ℕ) (l E : ℝ) (n : ℕ) (hn : n≤q-1) :
    Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E n=
      ACInstability.discreteFree E^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Transfer.discreteTransfer,Transfer.discreteTransferFrom,Nat.zero_add]
    rw [periodicBarrierSite_free q l n (by omega)]
    have hh := ih (by omega)
    change Transfer.discreteTransferFrom (fun k => periodicBarrierSite q l k) E 0 n=_ at hh
    rw [hh,sub_zero,pow_succ']

theorem periodicTransfer_one_period (q : ℕ) (hq : 1≤q) (l E : ℝ) :
    Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E q=
      Transfer.discreteCell E l (q-1) := by
  have hqeq : q=(q-1)+1 := by omega
  have hrec : Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E q=
      ACInstability.discreteFree (E-periodicBarrierSite q l ((q-1:ℕ):ℤ))*
        Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E (q-1) := by
    calc
      _ = Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E ((q-1)+1) := by rw [← hqeq]
      _ = _ := by simp only [Transfer.discreteTransfer,Transfer.discreteTransferFrom,Nat.zero_add]
  rw [hrec,periodicBarrierSite_last q hq l]
  rw [periodicTransfer_free_prefix q l E (q-1) le_rfl]
  rfl

def periodicMonodromy (q : ℕ) (l E : ℝ) (r : ℕ) : Transfer.Mat2 :=
  Transfer.discreteTransferFrom (fun k => periodicBarrierSite q l k) E r q

theorem periodicTransferFrom_shift_period (q : ℕ) (l E : ℝ) (a n : ℕ) :
    Transfer.discreteTransferFrom (fun k => periodicBarrierSite q l k) E (a+q) n=
      Transfer.discreteTransferFrom (fun k => periodicBarrierSite q l k) E a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Transfer.discreteTransferFrom,ih]
    congr 2
    have he : a+q+n=(a+n)+q := by omega
    rw [he,periodicBarrierSite_nat_add_period]

theorem periodicMonodromy_conjugate (q : ℕ) (l E : ℝ) (r : ℕ) :
    periodicMonodromy q l E r=
      Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E r*
        periodicMonodromy q l E 0*
      (Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E r)⁻¹ := by
  let v : ℕ → ℝ := fun k => periodicBarrierSite q l k
  let B := Transfer.discreteTransfer v E r
  have hr := Transfer.discreteTransferFrom_concat v E 0 r q
  have hq := Transfer.discreteTransferFrom_concat v E 0 q r
  simp only [Nat.zero_add] at hr hq
  have hshift := periodicTransferFrom_shift_period q l E 0 r
  rw [Nat.zero_add] at hshift
  change Transfer.discreteTransferFrom v E q r=Transfer.discreteTransferFrom v E 0 r at hshift
  rw [hshift] at hq
  have hc : periodicMonodromy q l E r*B=B*periodicMonodromy q l E 0 := by
    change Transfer.discreteTransferFrom v E r q*Transfer.discreteTransferFrom v E 0 r=
      Transfer.discreteTransferFrom v E 0 r*Transfer.discreteTransferFrom v E 0 q
    rw [← hr,← hq,Nat.add_comm r q]
  have hB : IsUnit B.det := by
    change IsUnit (Transfer.discreteTransfer v E r).det
    rw [Transfer.discreteTransfer_det]
    exact isUnit_one
  change periodicMonodromy q l E r=B*periodicMonodromy q l E 0*B⁻¹
  calc
    _ = (periodicMonodromy q l E r*B)*B⁻¹ := by
      rw [mul_assoc,Matrix.mul_nonsing_inv _ hB,mul_one]
    _ = _ := by rw [hc]

theorem periodicMonodromy_det (q : ℕ) (l E : ℝ) (r : ℕ) :
    (periodicMonodromy q l E r).det=1 :=
  Transfer.discreteTransferFrom_det _ _ _ _

theorem periodicMonodromy_trace (q : ℕ) (l E : ℝ) (r : ℕ) :
    Matrix.trace (periodicMonodromy q l E r)=Matrix.trace (periodicMonodromy q l E 0) := by
  rw [periodicMonodromy_conjugate,Matrix.trace_mul_comm,← mul_assoc,
    Matrix.nonsing_inv_mul _ (by rw [Transfer.discreteTransfer_det]; exact isUnit_one),one_mul]

theorem periodicMonodromy_source (q : ℕ) (hq : 1≤q) (l E : ℝ) :
    periodicMonodromy q l E 0=Transfer.discreteCell E l (q-1) :=
  periodicTransfer_one_period q hq l E

end ACInstability.Floquet
