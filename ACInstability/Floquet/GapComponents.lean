module

public import ACInstability.Floquet.GapData
public import Mathlib.Topology.Connected.Basic

/-! Actual connected components of quantitative monodromy gaps. In particular
the inner growth windows belong to every gap meeting a fixed interior box,
rather than to an arbitrarily selected set of phase centers.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Matrix Matrix.Norms.L2Operator
namespace ACInstability.Floquet
open Transfer

def transferGapSet (P : ℝ → Mat2) : Set ℝ := {x | 1 < |Matrix.trace (P x) / 2|}

namespace QuantitativeGapData
variable {a b c C r s L : ℝ} {amp phi : ℝ → ℝ} {P : ℝ → Mat2}

theorem gap_iff (h : QuantitativeGapData a b c C r s L amp phi P)
    (x : ℝ) (hx : x ∈ Icc a b) :
    x ∈ transferGapSet P ↔ 1 < amp x * |Real.cos (phi x)| := by
  change 1 < |Matrix.trace (P x) / 2| ↔ _
  rw [h.halftrace x hx, abs_mul,
    abs_of_nonneg (show 0 ≤ amp x by linarith [h.amp_one_le x hx])]

theorem reflected (h : QuantitativeGapData a b c C r s L amp phi P) :
    QuantitativeGapData (-b) (-a) c C r s L
      (fun x => amp (-x)) (fun x => -phi (-x)) (fun x => P (-x)) := by
  have hmem {x : ℝ} (hx : x ∈ Icc (-b) (-a)) : -x ∈ Icc a b := by
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨h.c_pos, h.C_pos, h.r_pos, h.s_pos, h.L_nonneg, h.r_le_half, h.lip_le,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h.phase_cont.comp continuous_neg.continuousOn (fun x hx => hmem hx)).neg
  · intro x hx y hy hxy
    have hh := h.phase_bounds (-y) (hmem hy) (-x) (hmem hx) (by linarith)
    constructor <;> linarith only [hh.1, hh.2]
  · intro x hx
    exact h.amp_one_le (-x) (hmem hx)
  · intro x hx
    exact h.amp_sq_lower (-x) (hmem hx)
  · intro x hx
    exact h.amp_sq_upper (-x) (hmem hx)
  · intro x hx y hy
    have hh := h.amp_lipschitz (-x) (hmem hx) (-y) (hmem hy)
    simpa only [neg_sub_neg, abs_sub_comm] using hh
  · intro x hx
    simpa only [Real.cos_neg] using h.halftrace (-x) (hmem hx)
  · intro x hx
    exact h.det_one (-x) (hmem hx)

end QuantitativeGapData

theorem abs_cos_eq_cos_shift (t : ℝ) (m : ℤ)
    (ht : t - (m : ℝ) * Real.pi ∈ Icc 0 (Real.pi / 2)) :
    |Real.cos t| = Real.cos (t - (m : ℝ) * Real.pi) := by
  have hh : |Real.cos (t - (m : ℝ) * Real.pi)| = |Real.cos t| := by
    rw [Real.cos_sub_int_mul_pi, abs_mul, abs_zpow]
    norm_num
  have hp : 0 ≤ Real.cos (t - (m : ℝ) * Real.pi) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  rw [abs_of_nonneg hp] at hh
  exact hh.symm

namespace QuantitativeGapData
variable {a b c C r s L : ℝ} {amp phi : ℝ → ℝ} {P : ℝ → Mat2}

theorem right_gap_segment (h : QuantitativeGapData a b c C r s L amp phi P)
    (z : ℝ) (hz : z ∈ Icc a b) (m : ℤ) (hcenter : phi z = (m : ℝ) * Real.pi)
    (x : ℝ) (hx : x ∈ Icc a b) (hzx : z ≤ x)
    (hphase : phi x - (m : ℝ) * Real.pi ≤ Real.pi / 2)
    (hgap : x ∈ transferGapSet P) : Icc z x ⊆ transferGapSet P := by
  intro y hy
  have hyab : y ∈ Icc a b := ⟨hz.1.trans hy.1, hy.2.trans hx.2⟩
  have hxy := h.phase_bounds y hyab x hx hy.2
  have hzy := h.phase_bounds z hz y hyab hy.1
  have hzxx := h.phase_bounds z hz x hx hzx
  have hdy : 0 ≤ phi y - (m : ℝ) * Real.pi := by
    rw [hcenter] at hzy
    exact (mul_nonneg h.c_pos.le (sub_nonneg.mpr hy.1)).trans hzy.1
  have hdx : 0 ≤ phi x - (m : ℝ) * Real.pi := by
    rw [hcenter] at hzxx
    exact (mul_nonneg h.c_pos.le (sub_nonneg.mpr hzx)).trans hzxx.1
  have hdyx : phi y - (m : ℝ) * Real.pi ≤ phi x - (m : ℝ) * Real.pi := by
    have hpos := (mul_nonneg h.c_pos.le (sub_nonneg.mpr hy.2)).trans hxy.1
    linarith
  by_cases hsmall : phi y - (m : ℝ) * Real.pi ≤ r
  · exact h.centered_is_gap y hyab m (by rw [abs_of_nonneg hdy]; exact hsmall)
  · have hcos := cosine_decrease_lower r
      (phi y - (m : ℝ) * Real.pi) (phi x - (m : ℝ) * Real.pi)
      h.r_pos.le (le_of_not_ge hsmall) hdyx hphase
    have hdiff : 0 ≤ x - y := sub_nonneg.mpr hy.2
    have hcosnon : 0 ≤ Real.cos (phi y - (m : ℝ) * Real.pi) -
        Real.cos (phi x - (m : ℝ) * Real.pi) :=
      (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 / Real.pi) h.r_pos.le)
        (sub_nonneg.mpr hdyx)).trans hcos
    have hgain : L * (x - y) ≤ amp y *
        (Real.cos (phi y - (m : ℝ) * Real.pi) - Real.cos (phi x - (m : ℝ) * Real.pi)) := by
      calc
        _ ≤ ((2 / Real.pi) * r * c) * (x - y) :=
          mul_le_mul_of_nonneg_right h.lip_le hdiff
        _ = ((2 / Real.pi) * r) * (c * (x - y)) := by ring
        _ ≤ ((2 / Real.pi) * r) *
            ((phi x - (m : ℝ) * Real.pi) - (phi y - (m : ℝ) * Real.pi)) := by
          apply mul_le_mul_of_nonneg_left _
            (mul_nonneg (by positivity : 0 ≤ 2 / Real.pi) h.r_pos.le)
          linarith only [hxy.1]
        _ ≤ _ := hcos
        _ ≤ _ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (h.amp_one_le y hyab) hcosnon
    have hxcos0 : 0 ≤ Real.cos (phi x - (m : ℝ) * Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hphase⟩
    have herr : (amp x - amp y) * Real.cos (phi x - (m : ℝ) * Real.pi) ≤ L * (x - y) := by
      calc
        _ ≤ |amp x - amp y| * Real.cos (phi x - (m : ℝ) * Real.pi) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hxcos0
        _ ≤ |amp x - amp y| := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (Real.cos_le_one _) (abs_nonneg (amp x - amp y))
        _ ≤ _ := by simpa only [abs_of_nonneg hdiff] using h.amp_lipschitz y hyab x hx
    have hmono : amp x * Real.cos (phi x - (m : ℝ) * Real.pi) ≤
        amp y * Real.cos (phi y - (m : ℝ) * Real.pi) := by
      nlinarith only [hgain, herr]
    have hgx := (h.gap_iff x hx).mp hgap
    rw [abs_cos_eq_cos_shift (phi x) m ⟨hdx, hphase⟩] at hgx
    apply (h.gap_iff y hyab).mpr
    rw [abs_cos_eq_cos_shift (phi y) m ⟨hdy, hdyx.trans hphase⟩]
    exact hgx.trans_le hmono

theorem segment_to_center (h : QuantitativeGapData a b c C r s L amp phi P)
    (z : ℝ) (hz : z ∈ Icc a b) (m : ℤ) (hcenter : phi z = (m : ℝ) * Real.pi)
    (x : ℝ) (hx : x ∈ Icc a b) (hphase : |phi x - (m : ℝ) * Real.pi| ≤ Real.pi / 2)
    (hgap : x ∈ transferGapSet P) : uIcc z x ⊆ transferGapSet P := by
  rcases le_total z x with hzx | hxz
  · rw [uIcc_of_le hzx]
    exact h.right_gap_segment z hz m hcenter x hx hzx (abs_le.mp hphase).2 hgap
  · intro y hy
    rw [uIcc_of_ge hxz] at hy
    have hz' : -z ∈ Icc (-b) (-a) := by constructor <;> linarith [hz.1, hz.2]
    have hx' : -x ∈ Icc (-b) (-a) := by constructor <;> linarith [hx.1, hx.2]
    have hm' : -phi (-(-z)) = ((-m : ℤ) : ℝ) * Real.pi := by
      simp only [neg_neg, Int.cast_neg, hcenter]
      ring
    have hp' : -phi (-(-x)) - ((-m : ℤ) : ℝ) * Real.pi ≤ Real.pi / 2 := by
      simp only [neg_neg, Int.cast_neg]
      linarith [(abs_le.mp hphase).1]
    have hg' : -x ∈ transferGapSet (fun t => P (-t)) := by
      simpa only [transferGapSet, mem_setOf_eq, neg_neg] using hgap
    have hh := h.reflected.right_gap_segment (-z) hz' (-m) hm' (-x) hx'
      (by linarith) hp' hg'
      (show -y ∈ Icc (-z) (-x) by constructor <;> linarith [hy.1, hy.2])
    simpa only [transferGapSet, mem_setOf_eq, neg_neg] using hh

theorem center_mem_component (h : QuantitativeGapData a b c C r s L amp phi P)
    (z : ℝ) (hz : z ∈ Icc a b) (m : ℤ) (hcenter : phi z = (m : ℝ) * Real.pi)
    (x : ℝ) (hx : x ∈ Icc a b) (hphase : |phi x - (m : ℝ) * Real.pi| ≤ Real.pi / 2)
    (hgap : x ∈ transferGapSet P) : z ∈ connectedComponentIn (transferGapSet P) x :=
  (isPreconnected_uIcc.subset_connectedComponentIn (by simp)
    (h.segment_to_center z hz m hcenter x hx hphase hgap)) (by simp)

end QuantitativeGapData

theorem component_between_barriers (G : Set ℝ) (x l u : ℝ) (hx : x ∈ G)
    (hlx : l < x) (hxu : x < u) (hl : l ∉ G) (hu : u ∉ G) :
    connectedComponentIn G x ⊆ Ioo l u := by
  intro y hy
  have hxc := mem_connectedComponentIn hx
  constructor
  · by_contra hn
    have hh := isPreconnected_connectedComponentIn.Icc_subset hy hxc
      (show l ∈ Icc y x by constructor <;> linarith)
    exact hl (connectedComponentIn_subset G x hh)
  · by_contra hn
    have hh := isPreconnected_connectedComponentIn.Icc_subset hxc hy
      (show u ∈ Icc x y by constructor <;> linarith)
    exact hu (connectedComponentIn_subset G x hh)
end ACInstability.Floquet
