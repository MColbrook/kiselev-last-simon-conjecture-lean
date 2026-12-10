module
public import ACInstability.Operators.Discrete
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Tactic.Positivity

/-! Actual diagonal multiplication by a bounded lattice potential tending
to zero is compact. Finite-coordinate operators converge in the genuine
operator norm; no compactness or relative-compactness premise is assumed. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped BoundedContinuousFunction InnerProductSpace ENNReal
namespace ACInstability.Discrete

def headPotentialOperator (v : ℕ →ᵇ ℝ) (N : ℕ) : State →L[ℂ] State :=
  ∑ n∈Finset.range N, (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).smulRight ((v n : ℂ) • delta n)

theorem headPotentialOperator_coordinate (v : ℕ →ᵇ ℝ) (N : ℕ) (u : State) (k : ℕ) :
    headPotentialOperator v N u k=if k<N then (v k : ℂ)*u k else 0 := by
  classical
  simp only [headPotentialOperator,ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply]
  by_cases hk : k<N
  · rw [if_pos hk,Finset.sum_eq_single k]
    · simp [delta,lp.single_apply,Pi.single_apply,smul_eq_mul,mul_comm]
      change (v k : ℂ)*u k=u k*(v k : ℂ)
      ring
    · intro b hb hbk
      simp [delta,lp.single_apply,Pi.single_apply,hbk,Ne.symm hbk]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hk))
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro b hb
    have hbk : b≠k := by
      intro heq
      subst b
      exact hk (Finset.mem_range.mp hb)
    simp [delta,lp.single_apply,Pi.single_apply,hbk,Ne.symm hbk]

theorem headPotentialOperator_compact (v : ℕ →ᵇ ℝ) (N : ℕ) :
    IsCompactOperator (headPotentialOperator v N : State → State) := by
  have hsum : headPotentialOperator v N∈compactOperator (RingHom.id ℂ) State State := by
    apply Submodule.sum_mem
    intro n hn
    have he : IsCompactOperator (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n : State → ℂ) :=
      isCompactOperator_of_locallyCompactSpace_dom _
    exact he.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ ((v n : ℂ) • delta n))
  convert hsum using 1
  simp only [compactOperator,Submodule.mem_mk,Set.mem_setOf_eq,IsCompactOperator]
  rfl

theorem potentialOperator_sub_head_norm_le (v : ℕ →ᵇ ℝ) (N : ℕ) (ε : ℝ) (hε : 0≤ε)
    (hv : ∀ k : ℕ, N≤k → |v k|≤ε) :
    ‖potentialOperator v-headPotentialOperator v N‖≤ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro u
  have h : ‖(potentialOperator v-headPotentialOperator v N) u‖≤‖(ε : ℂ) • u‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞)≠0)
    intro k
    change ‖potentialOperator v u k-headPotentialOperator v N u k‖≤‖(ε : ℂ)*u k‖
    rw [potentialOperator_coordinate,headPotentialOperator_coordinate]
    by_cases hk : k<N
    · simp only [if_pos hk,sub_self,norm_zero]
      exact norm_nonneg _
    · simp only [if_neg hk,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hε]
      exact mul_le_mul_of_nonneg_right (hv k (le_of_not_gt hk)) (norm_nonneg _)
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hε] using h

theorem headPotentialOperator_tendsto (v : ℕ →ᵇ ℝ)
    (hv : Tendsto (v : ℕ → ℝ) atTop (nhds 0)) :
    Tendsto (headPotentialOperator v) atTop (nhds (potentialOperator v)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hv (ε/2) (by positivity)
  refine ⟨N,?_⟩
  intro n hn
  rw [dist_eq_norm,norm_sub_rev]
  apply (potentialOperator_sub_head_norm_le v n (ε/2) (by positivity) ?_).trans_lt
    (half_lt_self hε)
  intro k hk
  have h := hN k (hn.trans hk)
  simpa only [Real.dist_eq,sub_zero] using h.le

theorem potentialOperator_compact_of_tendsto_zero (v : ℕ →ᵇ ℝ)
    (hv : Tendsto (v : ℕ → ℝ) atTop (nhds 0)) :
    IsCompactOperator (potentialOperator v : State → State) :=
  isCompactOperator_of_tendsto (headPotentialOperator_tendsto v hv)
    (Eventually.of_forall (headPotentialOperator_compact v))

end ACInstability.Discrete
