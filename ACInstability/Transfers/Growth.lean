module
public import ACInstability.Construction
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.Filter.AtTopBot.Field

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
namespace ACInstability.Transfer

theorem period_real_tendsto_atTop :
    Tendsto (fun j => (period j:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  intro j
  dsimp [period]
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (Nat.le_mul_self j)

theorem stepCount_real_tendsto_atTop :
    Tendsto (fun j => (stepCount j:ℝ)) atTop atTop := by
  simpa only [stepCount, Nat.cast_pow, Nat.cast_ofNat] using
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)

theorem period_mul_stepDrop (j : ℕ) :
    (period j:ℝ)*stepDrop j=(j:ℝ)/(stepCount j:ℝ) := by
  have hm : (stepCount j:ℝ) ≠ 0 := by exact_mod_cast (stepCount_pos j).ne'
  have hq : (period j:ℝ) ≠ 0 := by exact_mod_cast (period_pos j).ne'
  unfold stepDrop stepLength
  push_cast
  field_simp

theorem eventually_phase_mesh_small (K B : ℝ) (hK : 0≤K) (hB : 0≤B) :
    ∀ᶠ j : ℕ in atTop,
      ((period j:ℝ)*K+B)*stepDrop j ≤ barrierHeight j/4 := by
  have ht := phase_step_relative_tendsto_zero.const_mul (K+B)
  simp only [mul_zero] at ht
  have he : ∀ᶠ j : ℕ in atTop,
      (K+B)*(((j:ℝ)/(stepCount j:ℝ))/barrierHeight j) ≤ 1/4 := by
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))).mono (fun j hj => hj.le)
  filter_upwards [he] with j hj
  have hq : (1:ℝ)≤period j := by exact_mod_cast period_pos j
  have hp := mul_le_mul_of_nonneg_right (by nlinarith : (period j:ℝ)*K+B≤(period j:ℝ)*(K+B))
    (stepDrop_nonneg j)
  have heq : (period j:ℝ)*(K+B)*stepDrop j = (K+B)*((j:ℝ)/(stepCount j:ℝ)) := by
    rw [mul_right_comm, period_mul_stepDrop]
    ring
  rw [heq] at hp
  have hh := (div_le_iff₀ (barrierHeight_pos j)).mp
    (show (K+B)*((j:ℝ)/(stepCount j:ℝ))/barrierHeight j≤1/4 by simpa only [mul_div_assoc] using hj)
  linarith

theorem eventually_phase_span_large (B : ℝ) :
    ∀ᶠ j : ℕ in atTop,
      Real.pi ≤ ((period j:ℝ)/2-B)*((stepCount j:ℝ)-1)*stepDrop j := by
  have hq := (tendsto_atTop.1 period_real_tendsto_atTop (4*B))
  have hm := (tendsto_atTop.1 stepCount_real_tendsto_atTop 2)
  have hj := tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ)) (8*Real.pi)
  filter_upwards [hq,hm,hj] with j hjq hjm hj
  have hprod : (period j:ℝ)/4*((stepCount j:ℝ)/2) ≤
      ((period j:ℝ)/2-B)*((stepCount j:ℝ)-1) := by
    apply mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have hh := mul_le_mul_of_nonneg_right hprod (stepDrop_nonneg j)
  have heq : ((period j:ℝ)/4*((stepCount j:ℝ)/2))*stepDrop j=(j:ℝ)/8 := by
    have he := stepLength_mul_stepDrop j
    dsimp [stepLength] at he
    push_cast at he
    nlinarith
  rw [heq] at hh
  linarith

/-- The actual exponential growth in each block dominates its fixed number
of endpoints. -/
theorem exponential_growth_div_endpoints_tendsto_atTop :
    Tendsto (fun j : ℕ => Real.exp ((2:ℝ)^j/8)/((stepCount j:ℝ)+1)) atTop atTop := by
  have hj : Tendsto (fun j : ℕ => (j:ℝ)/(2:ℝ)^j) atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
  have hj' := hj.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/32))
  have he4 : 4<Real.exp 4 := by linarith [Real.add_one_le_exp (4:ℝ)]
  have hp := tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div (by norm_num : (0:ℝ)<4)).mpr he4)
  have hl := hp.const_mul_atTop (by norm_num : (0:ℝ)<1/2)
  apply tendsto_atTop_mono' atTop _ hl
  filter_upwards [hj'] with j hjj
  have hexp : 4*(j:ℝ)≤(2:ℝ)^j/8 := by
    have h := (div_lt_iff₀ (by positivity : 0<(2:ℝ)^j)).mp hjj
    linarith
  have hden : (stepCount j:ℝ)+1≤2*(4:ℝ)^j := by
    have hpow : (1:ℝ)≤4^j := one_le_pow₀ (by norm_num)
    simp only [stepCount, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  calc
    (1/2:ℝ)*(Real.exp 4/4)^j = Real.exp (4*(j:ℝ))/(2*(4:ℝ)^j) := by
      rw [div_pow, show 4*(j:ℝ)=(j:ℝ)*4 by ring, Real.exp_nat_mul]
      ring
    _ ≤ Real.exp ((2:ℝ)^j/8)/((stepCount j:ℝ)+1) :=
      div_le_div₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr hexp) (by positivity) hden
end ACInstability.Transfer
