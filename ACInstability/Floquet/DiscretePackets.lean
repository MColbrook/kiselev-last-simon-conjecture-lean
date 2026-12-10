module
public import ACInstability.Floquet.Bilateral
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

/-! Finite truncations of genuine two-sided recurrence solutions. The exact
defect has four boundary terms, so no artificial finite-volume spectrum is
used to stand in for the ordinary whole-line operator spectrum. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology InnerProductSpace BoundedContinuousFunction BigOperators
namespace ACInstability.Floquet

@[simp] theorem delta_norm (n : ℤ) : ‖delta n‖=1 := delta_orthonormal.norm_eq_one n

theorem potentialOperator_delta (v : ℤ →ᵇ ℝ) (n : ℤ) :
    potentialOperator v (delta n)=(v n:ℂ) •delta n := by
  ext k
  by_cases hk : k=n
  · subst k
    rfl
  · simp [potentialOperator_coordinate,delta,lp.single_apply,Pi.single_apply,hk]

theorem wholeJacobi_delta (v : ℤ →ᵇ ℝ) (n : ℤ) :
    wholeJacobi v (delta n)=delta (n-1)+delta (n+1)+(v n:ℂ) •delta n := by
  unfold wholeJacobi
  simp only [ContinuousLinearMap.add_apply,potentialOperator_delta]
  rw [show translate 1 (delta n)=delta (n+1) from translate_single 1 n 1,
    show translate (-1) (delta n)=delta (n-1) from translate_single (-1) n 1]
  abel

def finitePacket (u : ℕ → ℂ) (L : ℕ) : Lattice :=
  ∑ n∈Finset.range L,u n •delta (n:ℤ)

theorem finitePacket_succ (u : ℕ → ℂ) (L : ℕ) :
    finitePacket u (L+1)=finitePacket u L+u L •delta (L:ℤ) := by
  simp only [finitePacket,Finset.sum_range_succ]

theorem finitePacket_norm_sq (u : ℕ → ℂ) (L : ℕ) :
    ‖finitePacket u L‖^2=∑ n∈Finset.range L,‖u n‖^2 := by
  have ho : Orthonormal ℂ (fun n : ℕ => delta (n:ℤ)) :=
    delta_orthonormal.comp _ (by intro i j h; omega)
  have hi : inner ℂ (finitePacket u L) (finitePacket u L)=
      ∑ n∈Finset.range L,(starRingEnd ℂ) (u n)*u n := ho.inner_sum u u (Finset.range L)
  have hc (n : ℕ) : (starRingEnd ℂ) (u n)*u n=((‖u n‖^2:ℝ):ℂ) := by
    simpa only [Complex.ofReal_pow] using Complex.conj_mul' (u n)
  have hn : inner ℂ (finitePacket u L) (finitePacket u L)=((‖finitePacket u L‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hn] at hi
  simp only [hc] at hi
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum] using hi

theorem finitePacket_defect (v : ℤ →ᵇ ℝ) (E : ℝ) (u : ℕ → ℂ) (g : ℂ)
    (hzero : u 1=((E-v 0):ℂ)*u 0-g)
    (hrec : ∀ n : ℕ,u (n+2)=((E-v ((n+1:ℕ):ℤ)):ℂ)*u (n+1)-u n) (n : ℕ) :
    wholeJacobi v (finitePacket u (n+1))-(E:ℂ) •finitePacket u (n+1)=
      u 0 •delta (-1)-g •delta 0-u (n+1) •delta (n:ℤ)+u n •delta ((n+1:ℕ):ℤ) := by
  induction n with
  | zero =>
    have hp : finitePacket u 1=u 0 •delta 0 := by simp [finitePacket]
    rw [hp,map_smul,wholeJacobi_delta,hzero]
    simp only [zero_sub,Nat.cast_zero,Nat.cast_one,zero_add,sub_zero,Complex.ofReal_sub]
    module
  | succ n ih =>
    have hp := finitePacket_succ u (n+1)
    rw [hp,map_add,map_smul,smul_add,add_sub_add_comm,ih,wholeJacobi_delta]
    rw [hrec n]
    have hi : ((n+1:ℕ):ℤ)-1=(n:ℤ) := by omega
    have hi2 : ((n+1:ℕ):ℤ)+1=((n+2:ℕ):ℤ) := by omega
    rw [hi,hi2]
    module

theorem finitePacket_defect_norm_le (v : ℤ →ᵇ ℝ) (E : ℝ) (u : ℕ → ℂ) (g : ℂ)
    (hzero : u 1=((E-v 0):ℂ)*u 0-g)
    (hrec : ∀ n : ℕ,u (n+2)=((E-v ((n+1:ℕ):ℤ)):ℂ)*u (n+1)-u n) (n : ℕ) :
    ‖wholeJacobi v (finitePacket u (n+1))-(E:ℂ) •finitePacket u (n+1)‖≤
      ‖u 0‖+‖g‖+‖u (n+1)‖+‖u n‖ := by
  rw [finitePacket_defect v E u g hzero hrec n]
  have h1 := norm_add_le (u 0 •delta (-1)-g •delta 0-u (n+1) •delta (n:ℤ))
    (u n •delta ((n+1:ℕ):ℤ))
  have h2 := norm_sub_le (u 0 •delta (-1)-g •delta 0) (u (n+1) •delta (n:ℤ))
  have h3 := norm_sub_le (u 0 •delta (-1)) (g •delta 0)
  simp only [norm_smul,delta_norm,mul_one] at h1 h2 h3
  linarith

end ACInstability.Floquet
