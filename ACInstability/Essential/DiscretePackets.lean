module
public import ACInstability.Essential.Bounded
public import ACInstability.Operators.Discrete
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Escaping finite plane-wave packets for the actual free half-line Jacobi
operator. They are exactly normalized and orthogonal, and their defect has
four unit boundary terms. The phase construction includes both band edges. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped BoundedContinuousFunction InnerProductSpace BigOperators
namespace ACInstability.Discrete
open ACInstability.Essential

def freeJacobi : State →L[ℂ] State := jacobi 0

theorem freeJacobi_selfAdjoint : IsSelfAdjoint freeJacobi := jacobi_selfAdjoint 0

theorem freeJacobi_eq : freeJacobi=rightShift+leftShift := by
  have hz : potentialOperator 0=0 := by
    ext u n
    simp [potentialOperator_coordinate]
  simp only [freeJacobi,jacobi,hz,add_zero]

theorem freeJacobi_norm_le : ‖freeJacobi‖≤2 := by
  have hr : ‖rightShift‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro u
    change ‖rightShiftIsometry u‖≤1*‖u‖
    simpa only [one_mul] using (rightShiftIsometry.norm_map u).le
  have hl : ‖leftShift‖≤1 := by
    simpa only [leftShift,LinearIsometryEquiv.norm_map] using hr
  rw [freeJacobi_eq]
  exact (norm_add_le _ _).trans (by linarith)

theorem freeJacobi_delta_succ (n : ℕ) :
    freeJacobi (delta (n+1))=delta (n+2)+delta n := by
  rw [freeJacobi_eq]
  simp only [ContinuousLinearMap.add_apply,rightShift_delta,leftShift_delta_succ]

theorem freeJacobi_delta_pos (M : ℕ) (hM : 0<M) :
    freeJacobi (delta M)=delta (M+1)+delta (M-1) := by
  cases M with
  | zero => omega
  | succ m => simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel] using freeJacobi_delta_succ m

def freeDifference (E : ℝ) : State →L[ℂ] State := freeJacobi-(E : ℂ) • 1

theorem freeDifference_apply (E : ℝ) (u : State) :
    freeDifference E u=freeJacobi u-(E : ℂ) • u := rfl

theorem freeDifference_delta_pos (E : ℝ) (M : ℕ) (hM : 0<M) :
    freeDifference E (delta M)=delta (M+1)+delta (M-1)-(E : ℂ) • delta M := by
  rw [freeDifference_apply,freeJacobi_delta_pos M hM]

def wavePacket (q : ℂ) (M L : ℕ) : State :=
  ∑ j∈Finset.range L, q^j • delta (M+j)

theorem wavePacket_succ (q : ℂ) (M L : ℕ) :
    wavePacket q M (L+1)=wavePacket q M L+q^L • delta (M+L) := by
  simp only [wavePacket,Finset.sum_range_succ]

theorem wavePacket_norm_sq (q : ℂ) (hq : ‖q‖=1) (M L : ℕ) :
    ‖wavePacket q M L‖^2=(L : ℝ) := by
  have ho : Orthonormal ℂ (fun j : ℕ => delta (M+j)) :=
    delta_orthonormal.comp _ (fun _ _ h => Nat.add_left_cancel h)
  have hi : inner ℂ (wavePacket q M L) (wavePacket q M L)=(L : ℂ) := by
    calc
      _ = ∑ j∈Finset.range L, (starRingEnd ℂ) (q^j)*(q^j) :=
        ho.inner_sum (fun j => q^j) (fun j => q^j) (Finset.range L)
      _ = _ := by
        have hc (j : ℕ) : (starRingEnd ℂ) (q^j)*(q^j)=(1 : ℂ) := by
          simpa only [norm_pow,hq,one_pow,Complex.ofReal_one] using (Complex.conj_mul' (q^j))
        simp only [hc,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  have hn : inner ℂ (wavePacket q M L) (wavePacket q M L)=
      ((‖wavePacket q M L‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hn] at hi
  simpa only [Complex.ofReal_re,Complex.natCast_re] using congrArg Complex.re hi

theorem wavePacket_norm (q : ℂ) (hq : ‖q‖=1) (M L : ℕ) :
    ‖wavePacket q M L‖=Real.sqrt (L : ℝ) := by
  calc
    _ = Real.sqrt (‖wavePacket q M L‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by rw [wavePacket_norm_sq q hq M L]

theorem wavePacket_defect (E : ℝ) (q : ℂ)
    (hq : q^2-(E : ℂ)*q+1=0) (M : ℕ) (hM : 0<M) (n : ℕ) :
    freeDifference E (wavePacket q M (n+1))=
      delta (M-1)+(q-(E : ℂ)) • delta M-
        q^(n+1) • delta (M+n)+q^n • delta (M+n+1) := by
  induction n with
  | zero =>
    simp only [wavePacket,Nat.zero_add,Finset.sum_range_one,pow_zero,pow_one,one_smul,Nat.add_zero]
    rw [freeDifference_delta_pos E M hM]
    module
  | succ n ih =>
    rw [wavePacket_succ,map_add,map_smul,ih]
    have hidx : M+(n+1)=M+n+1 := by omega
    rw [hidx]
    have hd := freeDifference_delta_pos E (M+n+1) (by omega)
    rw [hd]
    have hc : q^n-(E : ℂ)*q^(n+1)=-(q^(n+2)) := by
      simp only [pow_succ]
      linear_combination q^n * hq
    have hidx' : M+(n+1)+1=M+n+1+1 := by omega
    simp only [Nat.add_sub_cancel,hidx,hidx']
    calc
      _ = delta (M-1)+(q-(E : ℂ)) • delta M+
          (q^n-(E : ℂ)*q^(n+1)) • delta (M+n+1)+
          q^(n+1) • delta (M+n+1+1) := by module
      _ = _ := by rw [hc];module

theorem wavePacket_defect_norm_le (E : ℝ) (q : ℂ)
    (hq : q^2-(E : ℂ)*q+1=0) (hqn : ‖q‖=1) (hqe : ‖q-(E : ℂ)‖=1)
    (M : ℕ) (hM : 0<M) (n : ℕ) :
    ‖freeDifference E (wavePacket q M (n+1))‖≤4 := by
  rw [wavePacket_defect E q hq M hM n]
  calc
    _ ≤ ‖delta (M-1)‖+‖(q-(E : ℂ)) • delta M‖+
        ‖q^(n+1) • delta (M+n)‖+‖q^n • delta (M+n+1)‖ := by
      linarith [norm_add_le (delta (M-1)) ((q-(E : ℂ)) • delta M),
        norm_sub_le (delta (M-1)+(q-(E : ℂ)) • delta M) (q^(n+1) • delta (M+n)),
        norm_add_le (delta (M-1)+(q-(E : ℂ)) • delta M-q^(n+1) • delta (M+n))
          (q^n • delta (M+n+1))]
    _ = _ := by
      simp [norm_smul,norm_pow,hqn,hqe,delta_orthonormal.norm_eq_one]
      norm_num

def packetStart (n : ℕ) : ℕ := (n+1)^2

theorem packetStart_pos (n : ℕ) : 0<packetStart n := by unfold packetStart;positivity

theorem packet_indices_ne (n m : ℕ) (hnm : n≠m) (j k : ℕ) (hj : j<n+1) (hk : k<m+1) :
    packetStart n+j≠packetStart m+k := by
  have hlt (a b : ℕ) (hab : a<b) : packetStart a+a<packetStart b := by
    have hsq : (a+2)^2≤(b+1)^2 := Nat.pow_le_pow_left (by omega) 2
    unfold packetStart
    nlinarith
  rcases lt_or_gt_of_ne hnm with hn | hm
  · have hh := hlt n m hn
    omega
  · have hh := hlt m n hm
    omega

theorem wavePacket_inner_eq_zero (q : ℂ) (n m : ℕ) (hnm : n≠m) :
    inner ℂ (wavePacket q (packetStart n) (n+1))
      (wavePacket q (packetStart m) (m+1))=0 := by
  unfold wavePacket
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro j hj
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro k hk
  have hne := packet_indices_ne n m hnm j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
  have hd := orthonormal_iff_ite.mp delta_orthonormal (packetStart n+j) (packetStart m+k)
  rw [if_neg hne] at hd
  rw [inner_smul_left,inner_smul_right,hd,mul_zero,mul_zero]

def unitWavePacket (q : ℂ) (n : ℕ) : State :=
  ((Real.sqrt ((n+1 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ • wavePacket q (packetStart n) (n+1)

theorem unitWavePacket_norm (q : ℂ) (hq : ‖q‖=1) (n : ℕ) :
    ‖unitWavePacket q n‖=1 := by
  have hp : 0<Real.sqrt ((n+1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [unitWavePacket,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,wavePacket_norm q hq,inv_mul_cancel₀ hp.ne']

theorem unitWavePacket_orthonormal (q : ℂ) (hq : ‖q‖=1) :
    Orthonormal ℂ (unitWavePacket q) := by
  rw [orthonormal_iff_ite]
  intro n m
  by_cases hnm : n=m
  · subst m
    rw [if_pos rfl,inner_self_eq_norm_sq_to_K,unitWavePacket_norm q hq]
    norm_num
  · rw [if_neg hnm,unitWavePacket,unitWavePacket,inner_smul_left,inner_smul_right,
      wavePacket_inner_eq_zero q n m hnm,mul_zero,mul_zero]

def phaseRoot (E : ℝ) : ℂ := ⟨E/2,Real.sqrt (1-(E/2)^2)⟩

theorem phaseRoot_properties (E : ℝ) (hE : E∈Icc (-2:ℝ) 2) :
    (phaseRoot E)^2-(E : ℂ)*phaseRoot E+1=0 ∧
      ‖phaseRoot E‖=1 ∧ ‖phaseRoot E-(E : ℂ)‖=1 := by
  have ha : 0≤1-(E/2)^2 := by nlinarith [hE.1,hE.2]
  have hs := Real.sq_sqrt ha
  have hn : ‖phaseRoot E‖^2=1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    dsimp only [phaseRoot]
    nlinarith
  have hd : ‖phaseRoot E-(E : ℂ)‖^2=1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [phaseRoot,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,sub_zero]
    nlinarith
  refine ⟨?_,by nlinarith [norm_nonneg (phaseRoot E)],by nlinarith [norm_nonneg (phaseRoot E-(E : ℂ))]⟩
  rw [pow_two]
  apply Complex.ext
  · simp only [phaseRoot,Complex.add_re,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.zero_re]
    nlinarith
  · simp only [phaseRoot,Complex.add_im,Complex.sub_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_im,Complex.zero_im]
    ring

end ACInstability.Discrete
