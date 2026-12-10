module
public import ACInstability.Floquet.BlochAlgebra

/-! Actual scalar solutions propagated by the literal periodic transfer.
Unit-modulus monodromy eigenstates give bounded Bloch values without choosing
an eigenbasis; this includes parabolic band edges. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology Matrix BigOperators
namespace ACInstability.Floquet

def blochState (q : ℕ) (l E : ℝ) (w : Fin 2 → ℂ) (n : ℕ) : Fin 2 → ℂ :=
  complexAction (Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E n) w

def blochValue (q : ℕ) (l E : ℝ) (w : Fin 2 → ℂ) (n : ℕ) : ℂ := blochState q l E w n 0

theorem blochState_zero (q : ℕ) (l E : ℝ) (w : Fin 2 → ℂ) : blochState q l E w 0=w :=
  complexAction_one w

theorem blochState_succ_first (q : ℕ) (l E : ℝ) (w : Fin 2 → ℂ) (n : ℕ) :
    blochState q l E w (n+1) 0=
      ((E-periodicBarrierSite q l n):ℂ)*blochState q l E w n 0-blochState q l E w n 1 := by
  have heq : Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E (n+1)=
      ACInstability.discreteFree (E-periodicBarrierSite q l n)*
        Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E n := by
    simp only [Transfer.discreteTransfer,Transfer.discreteTransferFrom,Nat.zero_add]
  rw [blochState,heq,complexAction_mul]
  simp [complexAction,complexMatrix,ACInstability.discreteFree,Matrix.mulVec,dotProduct,
    Fin.sum_univ_two,blochState]
  ring

theorem blochState_succ_second (q : ℕ) (l E : ℝ) (w : Fin 2 → ℂ) (n : ℕ) :
    blochState q l E w (n+1) 1=blochValue q l E w n := by
  have heq : Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E (n+1)=
      ACInstability.discreteFree (E-periodicBarrierSite q l n)*
        Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E n := by
    simp only [Transfer.discreteTransfer,Transfer.discreteTransferFrom,Nat.zero_add]
  rw [blochState,heq,complexAction_mul]
  simp [complexAction,complexMatrix,ACInstability.discreteFree,Matrix.mulVec,dotProduct,
    Fin.sum_univ_two,blochState,blochValue]

theorem blochValue_recurrence (q : ℕ) (l E : ℝ) (w : Fin 2 → ℂ) (n : ℕ) :
    blochValue q l E w (n+2)=
      ((E-periodicBarrierSite q l ((n+1:ℕ):ℤ)):ℂ)*blochValue q l E w (n+1)-
        blochValue q l E w n := by
  exact (blochState_succ_first q l E w (n+1)).trans
    (by rw [blochState_succ_second]; rfl)

theorem periodicTransfer_add_period_right (q : ℕ) (l E : ℝ) (n : ℕ) :
    Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E (n+q)=
      Transfer.discreteTransfer (fun k => periodicBarrierSite q l k) E n*
        periodicMonodromy q l E 0 := by
  have h := Transfer.discreteTransferFrom_concat (fun k => periodicBarrierSite q l k) E 0 q n
  simp only [Nat.zero_add] at h
  have hs := periodicTransferFrom_shift_period q l E 0 n
  simp only [Nat.zero_add] at hs
  rw [hs] at h
  simpa only [Transfer.discreteTransfer,periodicMonodromy,Nat.add_comm n q] using h

theorem blochState_add_period (q : ℕ) (l E : ℝ) (z : ℂ) (w : Fin 2 → ℂ)
    (hw : complexAction (periodicMonodromy q l E 0) w=z •w) (n : ℕ) :
    blochState q l E w (n+q)=z •blochState q l E w n := by
  rw [blochState,periodicTransfer_add_period_right,complexAction_mul,hw,complexAction_smul]
  rfl

theorem blochState_add_mul_period (q : ℕ) (l E : ℝ) (z : ℂ) (w : Fin 2 → ℂ)
    (hw : complexAction (periodicMonodromy q l E 0) w=z •w) (n k : ℕ) :
    blochState q l E w (n+k*q)=z^k •blochState q l E w n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : n+(k+1)*q=(n+k*q)+q := by rw [Nat.add_mul,one_mul]; omega
    rw [heq,blochState_add_period q l E z w hw,ih,smul_smul,pow_succ']

theorem blochValue_add_mul_norm (q : ℕ) (l E : ℝ) (z : ℂ) (hz : ‖z‖=1) (w : Fin 2 → ℂ)
    (hw : complexAction (periodicMonodromy q l E 0) w=z •w) (n k : ℕ) :
    ‖blochValue q l E w (n+k*q)‖=‖blochValue q l E w n‖ := by
  have h := congrArg (fun s : Fin 2 → ℂ => s 0) (blochState_add_mul_period q l E z w hw n k)
  change blochValue q l E w (n+k*q)=z^k*blochValue q l E w n at h
  rw [h,norm_mul,norm_pow,hz,one_pow,one_mul]

def blochCellMass (q : ℕ) (l E : ℝ) (w : Fin 2 → ℂ) : ℝ :=
  ∑ r∈Finset.range q,‖blochValue q l E w r‖^2

theorem blochCellMass_pos (q : ℕ) (hq : 2≤q) (l E : ℝ) (w : Fin 2 → ℂ) (hw : w≠0) :
    0<blochCellMass q l E w := by
  unfold blochCellMass
  by_cases h0 : w 0=0
  · have h1 : w 1≠0 := by
      intro hz
      apply hw
      ext i
      fin_cases i <;> simp [h0,hz]
    have hu1 : blochValue q l E w 1= -w 1 := by
      change blochState q l E w (0+1) 0= -w 1
      rw [blochState_succ_first,blochState_zero,h0,mul_zero,zero_sub]
    have hp : 0<‖blochValue q l E w 1‖^2 := by rw [hu1,norm_neg]; positivity
    exact hp.trans_le (Finset.single_le_sum
      (f:=fun n : ℕ => ‖blochValue q l E w n‖^2) (s:=Finset.range q) (a:=1)
      (fun n _ => sq_nonneg _) (Finset.mem_range.mpr (by omega : (1:ℕ)<q)))
  · have hu0 : blochValue q l E w 0=w 0 := congrArg (fun s : Fin 2 → ℂ => s 0) (blochState_zero q l E w)
    have hp : 0<‖blochValue q l E w 0‖^2 := by rw [hu0]; positivity
    exact hp.trans_le (Finset.single_le_sum
      (f:=fun n : ℕ => ‖blochValue q l E w n‖^2) (s:=Finset.range q) (a:=0)
      (fun n _ => sq_nonneg _) (Finset.mem_range.mpr (by omega : (0:ℕ)<q)))

theorem blochValue_sum_sq_periods (q : ℕ) (l E : ℝ) (z : ℂ) (hz : ‖z‖=1) (w : Fin 2 → ℂ)
    (hw : complexAction (periodicMonodromy q l E 0) w=z •w) (N : ℕ) :
    (∑ n∈Finset.range (N*q),‖blochValue q l E w n‖^2)=(N:ℝ)*blochCellMass q l E w := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    have hs : (∑ r∈Finset.range q,‖blochValue q l E w (N*q+r)‖^2)=blochCellMass q l E w := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Nat.add_comm (N*q) r,blochValue_add_mul_norm q l E z hz w hw]
    rw [hs,Nat.cast_add,Nat.cast_one]
    ring

end ACInstability.Floquet
