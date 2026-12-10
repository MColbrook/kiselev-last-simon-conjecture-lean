module

public import ACInstability.Floquet.GapComponents

/-! Whole connected components inside one phase cell. The conclusion concerns
every point of a gap, and supplies an interval of a fixed fraction of its width
on which the actual monodromy has a quantitative hyperbolic exponent. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Matrix Matrix.Norms.L2Operator
namespace ACInstability.Floquet
open Transfer

theorem abs_cos_shift (t : ℝ) (m : ℤ) :
    |Real.cos (t - (m : ℝ) * Real.pi)| = |Real.cos t| := by
  rw [Real.cos_sub_int_mul_pi, abs_mul, abs_zpow]
  norm_num

theorem abs_sin_shift (t : ℝ) (m : ℤ) :
    |Real.sin (t - (m : ℝ) * Real.pi)| = |Real.sin t| := by
  rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
  norm_num

namespace QuantitativeGapData
variable {a b c C r s L : ℝ} {amp phi : ℝ → ℝ} {P : ℝ → Mat2}

theorem phase_wall_not_gap (h : QuantitativeGapData a b c C r s L amp phi P)
    (y : ℝ) (hy : y ∈ Icc a b) (m : ℤ)
    (hw : phi y = (m : ℝ) * Real.pi - Real.pi / 2 ∨
      phi y = (m : ℝ) * Real.pi + Real.pi / 2) : y ∉ transferGapSet P := by
  have hc : |Real.cos (phi y)| = 0 := by
    rw [← abs_cos_shift (phi y) m]
    rcases hw with hw | hw
    · rw [hw, show (m:ℝ)*Real.pi-Real.pi/2-(m:ℝ)*Real.pi = -(Real.pi/2) by ring]
      simp
    · rw [hw, show (m:ℝ)*Real.pi+Real.pi/2-(m:ℝ)*Real.pi = Real.pi/2 by ring]
      simp
  rw [h.gap_iff y hy, hc, mul_zero]
  norm_num

theorem gap_sine_bound (h : QuantitativeGapData a b c C r s L amp phi P)
    (y : ℝ) (hy : y ∈ Icc a b) (hg : y ∈ transferGapSet P) :
    |Real.sin (phi y)| ≤ s := by
  have ht := (h.gap_iff y hy).mp hg
  have ha : 0 ≤ amp y := by linarith [h.amp_one_le y hy]
  have hs : Real.sin (phi y)^2 + Real.cos (phi y)^2 = 1 := Real.sin_sq_add_cos_sq _
  have hc : Real.cos (phi y)^2 ≤ 1 := Real.cos_sq_le_one _
  have hsq : 1 < amp y ^ 2 * Real.cos (phi y)^2 := by
    nlinarith [sq_abs (Real.cos (phi y)), mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1) ht]
  have hupper := mul_le_mul_of_nonneg_right (h.amp_sq_upper y hy) (sq_nonneg (Real.cos (phi y)))
  have hsmall : Real.sin (phi y)^2 ≤ s^2 := by
    nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1-Real.cos (phi y)^2 by linarith)]
  nlinarith [sq_abs (Real.sin (phi y)), abs_nonneg (Real.sin (phi y)), h.s_pos]

/-- A phase cell bounded by the two actual nongap walls. -/
theorem cell_component (h : QuantitativeGapData a b c C r s L amp phi P)
    (left z right : ℝ) (hl : left ∈ Icc a b) (hz : z ∈ Icc a b)
    (hr : right ∈ Icc a b) (m : ℤ)
    (hleft : phi left = (m:ℝ)*Real.pi-Real.pi/2)
    (hcenter : phi z = (m:ℝ)*Real.pi)
    (hright : phi right = (m:ℝ)*Real.pi+Real.pi/2)
    (x : ℝ) (hx : x ∈ Ioo left right) (hgap : x ∈ transferGapSet P) :
    z ∈ connectedComponentIn (transferGapSet P) x ∧
    Icc (z-r/C) (z+r/C) ⊆ connectedComponentIn (transferGapSet P) x ∧
    connectedComponentIn (transferGapSet P) x ⊆
      Icc (z-Real.pi*s/(2*c)) (z+Real.pi*s/(2*c)) ∧
    (∀ y ∈ Icc (z-r/C) (z+r/C), r/2 ≤ hyperbolicExponent (P y)) ∧
    (∀ y ∈ connectedComponentIn (transferGapSet P) x, ∀ n : ℤ,
      phi y=(n:ℝ)*Real.pi → y=z ∧ n=m) := by
  have hab : a ≤ b := hz.1.trans hz.2
  have hmono := h.phase_strictMonoOn
  have hlz : left < z := (hmono.lt_iff_lt hl hz).mp (by rw [hleft,hcenter]; linarith [Real.pi_pos])
  have hzr : z < right := (hmono.lt_iff_lt hz hr).mp (by rw [hcenter,hright]; linarith [Real.pi_pos])
  have hmem {y : ℝ} (hy : y ∈ Icc left right) : y ∈ Icc a b :=
    ⟨hl.1.trans hy.1,hy.2.trans hr.2⟩
  have hphase {y : ℝ} (hy : y ∈ Icc left right) :
      |phi y-(m:ℝ)*Real.pi| ≤ Real.pi/2 := by
    have h1 := hmono.monotoneOn hl (hmem hy) hy.1
    have h2 := hmono.monotoneOn (hmem hy) hr hy.2
    rw [hleft] at h1
    rw [hright] at h2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hxc := hmem ⟨hx.1.le,hx.2.le⟩
  have hzc := h.center_mem_component z hz m hcenter x hxc
    (hphase ⟨hx.1.le,hx.2.le⟩) hgap
  have hbar := component_between_barriers (transferGapSet P) x left right hgap hx.1 hx.2
    (h.phase_wall_not_gap left hl m (Or.inl hleft))
    (h.phase_wall_not_gap right hr m (Or.inr hright))
  have hlwidth := (h.phase_bounds left hl z hz hlz.le).2
  have hrwidth := (h.phase_bounds z hz right hr hzr.le).2
  rw [hleft,hcenter] at hlwidth
  rw [hcenter,hright] at hrwidth
  have hrl : r/C ≤ z-left := by
    apply (div_le_iff₀ h.C_pos).mpr
    nlinarith only [hlwidth, h.r_le_half, Real.two_le_pi]
  have hrr : r/C ≤ right-z := by
    apply (div_le_iff₀ h.C_pos).mpr
    nlinarith only [hrwidth, h.r_le_half, Real.two_le_pi]
  have hinnerbox {y : ℝ} (hy : y ∈ Icc (z-r/C) (z+r/C)) : y ∈ Icc left right := by
    constructor <;> linarith [hy.1,hy.2]
  have hnear {y : ℝ} (hy : y ∈ Icc (z-r/C) (z+r/C)) :
      |phi y-(m:ℝ)*Real.pi| ≤ r := by
    have hb := (h.phase_abs_bounds z hz y (hmem (hinnerbox hy))).2
    rw [hcenter] at hb
    have hd : |y-z| ≤ r/C := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
    calc
      _ ≤ C*|y-z| := hb
      _ ≤ C*(r/C) := mul_le_mul_of_nonneg_left hd h.C_pos.le
      _ = r := mul_div_cancel₀ _ h.C_pos.ne'
  have hinnergap : Icc (z-r/C) (z+r/C) ⊆ transferGapSet P :=
    fun y hy => h.centered_is_gap y (hmem (hinnerbox hy)) m (hnear hy)
  have hzin : z ∈ Icc (z-r/C) (z+r/C) := by
    have hp : 0 ≤ r/C := div_nonneg h.r_pos.le h.C_pos.le
    constructor <;> linarith
  have hinner := isPreconnected_Icc.subset_connectedComponentIn hzin hinnergap
  rw [← connectedComponentIn_eq hzc] at hinner
  refine ⟨hzc,hinner,?_,?_,?_⟩
  · intro y hy
    have hycell := hbar hy
    have hyab := hmem ⟨hycell.1.le,hycell.2.le⟩
    have hsin := h.gap_sine_bound y hyab (connectedComponentIn_subset _ _ hy)
    have hj := Real.mul_abs_le_abs_sin (hphase ⟨hycell.1.le,hycell.2.le⟩)
    rw [abs_sin_shift] at hj
    have hp := (h.phase_abs_bounds z hz y hyab).1
    rw [hcenter] at hp
    have hb : |y-z| ≤ Real.pi*s/(2*c) := by
      apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) h.c_pos)).mpr
      have hh := mul_le_mul_of_nonneg_left (hj.trans hsin) Real.pi_pos.le
      field_simp [Real.pi_ne_zero] at hh
      rw [mul_comm Real.pi (m:ℝ)] at hh
      nlinarith only [hh,hp]
    exact ⟨by linarith [(abs_le.mp hb).1],by linarith [(abs_le.mp hb).2]⟩
  · intro y hy
    exact (h.centered_gap_margin y (hmem (hinnerbox hy)) m (hnear hy)).2
  · intro y hy n hn
    have hycell := hbar hy
    have hymem := hmem ⟨hycell.1.le,hycell.2.le⟩
    have h1 := hmono hl hymem hycell.1
    have h2 := hmono hymem hr hycell.2
    rw [hleft,hn] at h1
    rw [hright,hn] at h2
    have hnm : n=m := by
      have hn1 : (m:ℝ)-1 < (n:ℝ) := by nlinarith only [h1, Real.pi_pos]
      have hn2 : (n:ℝ) < (m:ℝ)+1 := by nlinarith only [h2, Real.pi_pos]
      have hi1 : m-1<n := by exact_mod_cast hn1
      have hi2 : n<m+1 := by exact_mod_cast hn2
      omega
    refine ⟨hmono.injOn hymem hz ?_,hnm⟩
    rw [hn,hnm,hcenter]

theorem adjacent_center_spacing (h : QuantitativeGapData a b c C r s L amp phi P)
    (z w : ℝ) (hz : z ∈ Icc a b) (hw : w ∈ Icc a b) (m : ℤ)
    (hzm : phi z=(m:ℝ)*Real.pi) (hwm : phi w=((m:ℝ)+1)*Real.pi) :
    Real.pi/C ≤ w-z ∧ w-z ≤ Real.pi/c := by
  have hzw := (h.phase_strictMonoOn.lt_iff_lt hz hw).mp
    (show phi z<phi w by rw [hzm,hwm]; linarith [Real.pi_pos])
  have hb := h.phase_bounds z hz w hw hzw.le
  rw [hzm,hwm] at hb
  constructor
  · apply (div_le_iff₀ h.C_pos).mpr
    nlinarith only [hb.2]
  · apply (le_div_iff₀ h.c_pos).mpr
    nlinarith only [hb.1]

end QuantitativeGapData
end ACInstability.Floquet
