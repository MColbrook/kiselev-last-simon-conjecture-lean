module

public import ACInstability.Transfers.ExactHyperbolic
public import ACInstability.Transfers.Gap
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Quantitative phase/amplitude data used to prove the literal gap geometry.
The source-specific builders prove every field for the actual monodromies.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
namespace ACInstability.Floquet
open Transfer

structure QuantitativeGapData (a b cRate CRate r s L : ℝ)
    (amp phi : ℝ → ℝ) (P : ℝ → Mat2) : Prop where
  c_pos : 0 < cRate
  C_pos : 0 < CRate
  r_pos : 0 < r
  s_pos : 0 < s
  L_nonneg : 0 ≤ L
  r_le_half : r ≤ 1 / 2
  lip_le : L ≤ (2 / Real.pi) * r * cRate
  phase_cont : ContinuousOn phi (Icc a b)
  phase_bounds : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
    cRate * (y - x) ≤ phi y - phi x ∧ phi y - phi x ≤ CRate * (y - x)
  amp_one_le : ∀ x ∈ Icc a b, 1 ≤ amp x
  amp_sq_lower : ∀ x ∈ Icc a b, 1 + 4 * r ^ 2 ≤ amp x ^ 2
  amp_sq_upper : ∀ x ∈ Icc a b, amp x ^ 2 ≤ 1 + s ^ 2
  amp_lipschitz : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
    |amp y - amp x| ≤ L * |y - x|
  halftrace : ∀ x ∈ Icc a b, Matrix.trace (P x) / 2 = amp x * Real.cos (phi x)
  det_one : ∀ x ∈ Icc a b, (P x).det = 1

namespace QuantitativeGapData
variable {a b c C r s L : ℝ} {amp phi : ℝ → ℝ} {P : ℝ → Mat2}

theorem phase_strictMonoOn (h : QuantitativeGapData a b c C r s L amp phi P) :
    StrictMonoOn phi (Icc a b) := by
  intro x hx y hy hxy
  have hl := (h.phase_bounds x hx y hy hxy.le).1
  have hp := mul_pos h.c_pos (sub_pos.mpr hxy)
  linarith

theorem phase_abs_bounds (h : QuantitativeGapData a b c C r s L amp phi P)
    (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) :
    c * |y - x| ≤ |phi y - phi x| ∧ |phi y - phi x| ≤ C * |y - x| := by
  rcases le_total x y with hxy | hyx
  · have hb := h.phase_bounds x hx y hy hxy
    have hp : 0 ≤ phi y - phi x := (mul_nonneg h.c_pos.le (sub_nonneg.mpr hxy)).trans hb.1
    simpa only [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg hp] using hb
  · have hb := h.phase_bounds y hy x hx hyx
    have hp : 0 ≤ phi x - phi y := (mul_nonneg h.c_pos.le (sub_nonneg.mpr hyx)).trans hb.1
    rw [abs_sub_comm y x, abs_sub_comm (phi y) (phi x)]
    simpa only [abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg hp] using hb

theorem centered_gap_margin (h : QuantitativeGapData a b c C r s L amp phi P)
    (x : ℝ) (hx : x ∈ Icc a b) (m : ℤ) (hnear : |phi x - (m : ℝ) * Real.pi| ≤ r) :
    1 + r ^ 2 ≤ (Matrix.trace (P x) / 2) ^ 2 ∧
    r / 2 ≤ hyperbolicExponent (P x) := by
  have hcos := cos_sq_lower_near_pi_multiple (phi x) r m h.r_pos.le hnear
  have hnon : 0 ≤ 1 - r ^ 2 := by nlinarith [h.r_le_half, h.r_pos]
  have hprod : (1 + 4 * r ^ 2) * (1 - r ^ 2) ≤ (Matrix.trace (P x) / 2) ^ 2 := by
    rw [h.halftrace x hx, mul_pow]
    exact (mul_le_mul_of_nonneg_right (h.amp_sq_lower x hx) hnon).trans
      (mul_le_mul_of_nonneg_left hcos (sq_nonneg (amp x)))
  have hmargin : 1 + r ^ 2 ≤ (Matrix.trace (P x) / 2) ^ 2 := by
    nlinarith only [hprod, sq_nonneg r, h.r_le_half,
      mul_nonneg (sq_nonneg r) (show 0 ≤ 1 - 4 * r ^ 2 by nlinarith [h.r_pos, h.r_le_half])]
  exact ⟨hmargin, hyperbolicExponent_lower (P x) r h.r_pos (by linarith [h.r_le_half]) hmargin⟩

theorem centered_is_gap (h : QuantitativeGapData a b c C r s L amp phi P)
    (x : ℝ) (hx : x ∈ Icc a b) (m : ℤ) (hnear : |phi x - (m : ℝ) * Real.pi| ≤ r) :
    1 < |Matrix.trace (P x) / 2| := by
  have hm := (h.centered_gap_margin x hx m hnear).1
  have hd := abs_nonneg (Matrix.trace (P x) / 2)
  have hs := sq_abs (Matrix.trace (P x) / 2)
  nlinarith [sq_pos_of_pos h.r_pos]

end QuantitativeGapData

theorem cosine_decrease_lower (r u v : ℝ) (hr : 0 ≤ r) (hru : r ≤ u)
    (huv : u ≤ v) (hv : v ≤ Real.pi / 2) :
    (2 / Real.pi) * r * (v - u) ≤ Real.cos u - Real.cos v := by
  have hb (t : ℝ) (ht : t ∈ Icc u v) : (2 / Real.pi) * r ≤ Real.sin t := by
    have ht0 : 0 ≤ t := hr.trans (hru.trans ht.1)
    have htπ : t ≤ Real.pi / 2 := ht.2.trans hv
    exact (mul_le_mul_of_nonneg_left (hru.trans ht.1)
      (by positivity : 0 ≤ 2 / Real.pi)).trans (Real.mul_le_sin ht0 htπ)
  have hh := intervalIntegral.integral_mono_on huv
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (2 / Real.pi) * r) volume u v)
    (Real.continuous_sin.intervalIntegrable u v) hb
  rw [intervalIntegral.integral_const, integral_sin] at hh
  simpa only [smul_eq_mul, mul_comm] using hh
end ACInstability.Floquet
