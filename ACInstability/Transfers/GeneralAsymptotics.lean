module
public import ACInstability.Transfers.Growth

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
namespace ACInstability.Transfer

theorem eventually_phase_mesh_small_general (K B c : ℝ)
    (hK : 0≤K) (hB : 0≤B) (hc : 0<c) :
    ∀ᶠ j : ℕ in atTop,
      ((period j:ℝ)*K+B)*stepDrop j≤c*barrierHeight j := by
  have he := eventually_phase_mesh_small (K/(4*c)) (B/(4*c)) (by positivity) (by positivity)
  filter_upwards [he] with j hj
  have h := mul_le_mul_of_nonneg_left hj (by positivity : 0≤4*c)
  have hleft : 4*c*(((period j:ℝ)*(K/(4*c))+B/(4*c))*stepDrop j) =
      ((period j:ℝ)*K+B)*stepDrop j := by field_simp
  rw [hleft] at h
  nlinarith

theorem eventually_phase_span_large_general (c B : ℝ) (hc : 0<c) :
    ∀ᶠ j : ℕ in atTop,
      Real.pi≤(c*(period j:ℝ)-B)*((stepCount j:ℝ)-1)*stepDrop j := by
  have hq := tendsto_atTop.1 period_real_tendsto_atTop (2*B/c)
  have hm := tendsto_atTop.1 stepCount_real_tendsto_atTop 2
  have hj := tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ)) (4*Real.pi/c)
  filter_upwards [hq,hm,hj] with j hjq hjm hj
  have hscale : 2*B≤c*(period j:ℝ) := by
    have hh := (div_le_iff₀ hc).mp hjq
    nlinarith
  have hp : (c*(period j:ℝ)/2)*((stepCount j:ℝ)/2)≤
      (c*(period j:ℝ)-B)*((stepCount j:ℝ)-1) := by
    apply mul_le_mul (by linarith) (by linarith) (by positivity) (by nlinarith)
  have hh := mul_le_mul_of_nonneg_right hp (stepDrop_nonneg j)
  have heq : ((c*(period j:ℝ)/2)*((stepCount j:ℝ)/2))*stepDrop j=c*(j:ℝ)/4 := by
    have he := stepLength_mul_stepDrop j
    dsimp [stepLength] at he
    push_cast at he
    calc
      _ = c*((stepCount j:ℝ)*(period j:ℝ)*stepDrop j)/4 := by ring
      _ = _ := by rw [he]
  rw [heq] at hh
  have hj' := (div_le_iff₀ hc).mp hj
  nlinarith

theorem exponential_growth_div_endpoints_tendsto_atTop_general (a : ℝ) (ha : 0<a) :
    Tendsto (fun j : ℕ => Real.exp (a*(2:ℝ)^j)/((stepCount j:ℝ)+1)) atTop atTop := by
  have hj : Tendsto (fun j : ℕ => (j:ℝ)/(2:ℝ)^j) atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
  have hj' := hj.eventually (gt_mem_nhds (by positivity : (0:ℝ)<a/4))
  have he4 : 4<Real.exp 4 := by linarith [Real.add_one_le_exp (4:ℝ)]
  have hp := tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div (by norm_num : (0:ℝ)<4)).mpr he4)
  have hl := hp.const_mul_atTop (by norm_num : (0:ℝ)<1/2)
  apply tendsto_atTop_mono' atTop _ hl
  filter_upwards [hj'] with j hjj
  have hexp : 4*(j:ℝ)≤a*(2:ℝ)^j := by
    have h := (div_lt_iff₀ (by positivity : 0<(2:ℝ)^j)).mp hjj
    linarith
  have hden : (stepCount j:ℝ)+1≤2*(4:ℝ)^j := by
    have hpow : (1:ℝ)≤4^j := one_le_pow₀ (by norm_num)
    simp only [stepCount,Nat.cast_pow,Nat.cast_ofNat]
    linarith
  calc
    (1/2:ℝ)*(Real.exp 4/4)^j = Real.exp (4*(j:ℝ))/(2*(4:ℝ)^j) := by
      rw [div_pow,show 4*(j:ℝ)=(j:ℝ)*4 by ring,Real.exp_nat_mul]
      ring
    _ ≤ Real.exp (a*(2:ℝ)^j)/((stepCount j:ℝ)+1) :=
      div_le_div₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr hexp) (by positivity) hden
end ACInstability.Transfer
