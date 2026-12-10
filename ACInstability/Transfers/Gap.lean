module
public import ACInstability.Transfers.Hyperbolic
public import ACInstability.Transfers.DiscreteCell
public import ACInstability.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Quantitative gap growth for the genuine cell matrices. All phase windows
and exponential constants are explicit; no Floquet spectral assertion is
needed for this transfer estimate. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace ACInstability.Transfer

theorem cos_sq_lower_near_pi_multiple (ψ u : ℝ) (m : ℤ)
    (hu : 0≤u) (hnear : |ψ-(m:ℝ)*Real.pi|≤u) :
    1-u^2 ≤ (Real.cos ψ)^2 := by
  have hs := Real.abs_sin_sub_sin_le ψ ((m:ℝ)*Real.pi)
  rw [Real.sin_int_mul_pi, sub_zero] at hs
  have hb : |Real.sin ψ|≤u := hs.trans hnear
  have hsq : (Real.sin ψ)^2≤u^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Real.sin ψ)) hb 2
  nlinarith [Real.sin_sq_add_cos_sq ψ]

theorem phase_hyperbolic_power_lower (A : Mat2) (amp ψ u : ℝ)
    (hdet : A.det=1) (hu : 0<u) (hu1 : u≤1/2)
    (hamp : 1+4*u^2≤amp^2)
    (htrace : Matrix.trace A/2=amp*Real.cos ψ)
    (m : ℤ) (hnear : |ψ-(m:ℝ)*Real.pi|≤u) (n : ℕ) :
    Real.exp ((u/2)*(n:ℝ)) ≤ ‖A^n‖ := by
  have hcos := cos_sq_lower_near_pi_multiple ψ u m hu.le hnear
  have hpos : 0≤1-u^2 := by nlinarith
  have hd : (1+4*u^2)*(1-u^2) ≤ (Matrix.trace A/2)^2 := by
    rw [htrace, mul_pow]
    exact (mul_le_mul_of_nonneg_right hamp hpos).trans
      (mul_le_mul_of_nonneg_left hcos (sq_nonneg amp))
  have hgap := ACInstability.gap_margin (4*u^2) u (Matrix.trace A/2)
    (by positivity) (by nlinarith) (by nlinarith) hd
  exact hyperbolic_power_lower A u hdet hu (by linarith) (by nlinarith) n

@[expose] def discretePhase (k l : ℝ) (n : ℕ) : ℝ :=
  ((n:ℝ)+1)*k+Real.arctan (l/(2*Real.sin k))

theorem phase_amplitude_identity (a t : ℝ) :
    Real.sqrt (1+a^2)*Real.cos (t+Real.arctan a)=Real.cos t-a*Real.sin t := by
  rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan]
  have hn : Real.sqrt (1+a^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp

theorem normalizedDiscreteCell_trace (k l : ℝ) (n : ℕ) (hk : Real.sin k ≠ 0) :
    Matrix.trace (normalizedDiscreteCell k l n)=
      Matrix.trace (discreteCell (2*Real.cos k) l n) := by
  have hu : IsUnit (ACInstability.discreteBasis k).det := by
    rw [ACInstability.discreteBasis_det]
    exact isUnit_iff_ne_zero.mpr hk
  unfold normalizedDiscreteCell
  rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul]

theorem discreteCell_phase_trace (k l : ℝ) (n : ℕ) (hk : Real.sin k ≠ 0) :
    Matrix.trace (discreteCell (2*Real.cos k) l n)/2 =
      Real.sqrt (1+(l/(2*Real.sin k))^2)*Real.cos (discretePhase k l n) := by
  rw [← normalizedDiscreteCell_trace k l n hk, normalizedDiscreteCell_eq k l n hk,
    ACInstability.shear_rotation_half_trace]
  rw [discretePhase, phase_amplitude_identity]
  ring

/-- The discrete gap window can use the universal constants 1/4 and 1/8;
the compact-energy constants are needed only to locate a sampled phase. -/
theorem discreteCell_gap_growth (k l : ℝ) (n : ℕ) (hk : Real.sin k ≠ 0)
    (hl : 0<l) (hl2 : l≤2) (m : ℤ)
    (hnear : |discretePhase k l n-(m:ℝ)*Real.pi|≤l/4) (r : ℕ) :
    Real.exp ((l/8)*(r:ℝ)) ≤ ‖(discreteCell (2*Real.cos k) l n)^r‖ := by
  rw [show l/8=(l/4)/2 by ring]
  apply phase_hyperbolic_power_lower _ _ _ (l/4)
    (ACInstability.discrete_period_det _ _ _) (by positivity) (by linarith) _
    (discreteCell_phase_trace k l n hk) m hnear r
  rw [Real.sq_sqrt (by positivity)]
  have hs : (Real.sin k)^2≤1 := by
    nlinarith [Real.sin_sq_add_cos_sq k, sq_nonneg (Real.cos k)]
  have hden : 0<(2*Real.sin k)^2 := sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hk)
  have hratio : l^2/4≤l^2/(2*Real.sin k)^2 :=
    div_le_div_of_nonneg_left (sq_nonneg l) hden (by nlinarith)
  calc
    1+4*(l/4)^2 = 1+l^2/4 := by ring
    _ ≤ 1+l^2/(2*Real.sin k)^2 := by linarith [hratio]
    _ = 1+(l/(2*Real.sin k))^2 := by rw [div_pow]
end ACInstability.Transfer
