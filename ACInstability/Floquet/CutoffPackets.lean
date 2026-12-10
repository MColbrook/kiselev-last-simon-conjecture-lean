/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Floquet.SmoothCutoff
public import ACInstability.Floquet.WholeLineWeakConverse
public import ACInstability.Floquet.WholeLineOperator

/-! Genuine weak-H² cutoff packets for locally absolutely continuous ODE
solutions. The negative extension may be arbitrary and locally AC: the
cutoff vanishes there. The differential equation is only used almost
everywhere on the positive half-line, so potential jumps cause no problem.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace
namespace ACInstability.Floquet
open WholeLine

theorem continuous_of_locally_ac (F : ℝ → ℂ)
    (hF : ∀ a b, AbsolutelyContinuousOnInterval F a b) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : ContinuousOn F (Icc (x-1) (x+1)) := by
    simpa only [uIcc_of_le (show x-1 ≤ x+1 by linarith)] using
      (hF (x-1) (x+1)).continuousOn
  exact h.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

def cutoffValue (L : ℝ) (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  (smoothCutoff L x : ℂ) * F x

def cutoffFirst (L : ℝ) (F G : ℝ → ℂ) (x : ℝ) : ℂ :=
  (smoothCutoffD L x : ℂ) * F x + (smoothCutoff L x : ℂ) * G x

def cutoffError (L : ℝ) (F G : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(smoothCutoffDD L x : ℂ) * F x - 2 * (smoothCutoffD L x : ℂ) * G x

def cutoffSecond (V : BoundedRealPotential) (E L : ℝ) (F G : ℝ → ℂ) (x : ℝ) : ℂ :=
  -cutoffError L F G x + (V x : ℂ) * cutoffValue L F x - (E : ℂ) * cutoffValue L F x

theorem cutoffValue_continuous (L : ℝ) (F : ℝ → ℂ) (hF : Continuous F) :
    Continuous (cutoffValue L F) :=
  (Complex.continuous_ofReal.comp (smoothCutoff_smooth L).continuous).mul hF

theorem cutoffFirst_continuous (L : ℝ) (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G) : Continuous (cutoffFirst L F G) :=
  ((Complex.continuous_ofReal.comp (smoothCutoffD_smooth L).continuous).mul hF).add
    ((Complex.continuous_ofReal.comp (smoothCutoff_smooth L).continuous).mul hG)

theorem cutoffError_continuous (L : ℝ) (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G) : Continuous (cutoffError L F G) :=
  ((Complex.continuous_ofReal.comp (smoothCutoffDD_smooth L).continuous).neg.mul hF).sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (smoothCutoffD_smooth L).continuous)).mul hG)

theorem cutoffValue_compact (L : ℝ) (F : ℝ → ℂ) : HasCompactSupport (cutoffValue L F) :=
  ((smoothCutoff_compact L).comp_left (show ((0:ℝ):ℂ)=0 by simp)).mul_right

theorem cutoffFirst_compact (L : ℝ) (F G : ℝ → ℂ) :
    HasCompactSupport (cutoffFirst L F G) :=
  (((smoothCutoffD_compact L).comp_left (show ((0:ℝ):ℂ)=0 by simp)).mul_right).add
    (((smoothCutoff_compact L).comp_left (show ((0:ℝ):ℂ)=0 by simp)).mul_right)

theorem cutoffError_compact (L : ℝ) (F G : ℝ → ℂ) :
    HasCompactSupport (cutoffError L F G) :=
  ((((smoothCutoffDD_compact L).comp_left (show ((0:ℝ):ℂ)=0 by simp)).neg).mul_right).sub
    ((((smoothCutoffD_compact L).comp_left (show ((0:ℝ):ℂ)=0 by simp)).mul_left).mul_right)

theorem cutoffValue_memLp (L : ℝ) (F : ℝ → ℂ) (hF : Continuous F) :
    MemLp (cutoffValue L F) 2 volume :=
  (cutoffValue_continuous L F hF).memLp_of_hasCompactSupport (cutoffValue_compact L F)

theorem cutoffFirst_memLp (L : ℝ) (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) :
    MemLp (cutoffFirst L F G) 2 volume :=
  (cutoffFirst_continuous L F G hF hG).memLp_of_hasCompactSupport (cutoffFirst_compact L F G)

theorem cutoffError_memLp (L : ℝ) (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G) :
    MemLp (cutoffError L F G) 2 volume :=
  (cutoffError_continuous L F G hF hG).memLp_of_hasCompactSupport (cutoffError_compact L F G)

theorem potential_mul_memLp (V : BoundedRealPotential) (F : ℝ → ℂ) (hF : MemLp F 2 volume) :
    MemLp (fun x => (V x:ℂ)*F x) 2 volume := by
  apply MemLp.of_le_mul hF
  · exact (Complex.continuous_ofReal.measurable.comp V.measurable).aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (V.abs_le x) (norm_nonneg _)

theorem cutoffSecond_memLp (V : BoundedRealPotential) (E L : ℝ) (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G) : MemLp (cutoffSecond V E L F G) 2 volume :=
  (((cutoffError_memLp L F G hF hG).neg).add
    (potential_mul_memLp V (cutoffValue L F) (cutoffValue_memLp L F hF))).sub
    ((cutoffValue_memLp L F hF).const_mul (E:ℂ))

theorem smoothCutoff_locally_ac (L a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => (smoothCutoff L x : ℂ)) a b := by
  apply Complex.ofRealCLM.lipschitz.comp_absolutelyContinuousOnInterval
  exact ((smoothCutoff_smooth L).of_le (show (1:ℕ∞ω)≤∞ by simp)).contDiffOn.absolutelyContinuousOnInterval

theorem smoothCutoffD_locally_ac (L a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => (smoothCutoffD L x : ℂ)) a b := by
  apply Complex.ofRealCLM.lipschitz.comp_absolutelyContinuousOnInterval
  exact ((smoothCutoffD_smooth L).of_le (show (1:ℕ∞ω)≤∞ by simp)).contDiffOn.absolutelyContinuousOnInterval

theorem cutoffValue_locally_ac (L : ℝ) (F : ℝ → ℂ)
    (hF : ∀ a b, AbsolutelyContinuousOnInterval F a b) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (cutoffValue L F) a b := by
  exact bilinear_absolutelyContinuousOnInterval (ContinuousLinearMap.mul ℝ ℂ)
    _ _ a b (smoothCutoff_locally_ac L a b) (hF a b)

theorem cutoffFirst_locally_ac (L : ℝ) (F G : ℝ → ℂ)
    (hF : ∀ a b, AbsolutelyContinuousOnInterval F a b)
    (hG : ∀ a b, AbsolutelyContinuousOnInterval G a b) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (cutoffFirst L F G) a b := by
  exact (bilinear_absolutelyContinuousOnInterval (ContinuousLinearMap.mul ℝ ℂ)
    _ _ a b (smoothCutoffD_locally_ac L a b) (hF a b)).add
    (bilinear_absolutelyContinuousOnInterval (ContinuousLinearMap.mul ℝ ℂ)
      _ _ a b (smoothCutoff_locally_ac L a b) (hG a b))

theorem cutoffFirst_zero_neg (L : ℝ) (hL : 2 ≤ L) (F G : ℝ → ℂ)
    (x : ℝ) (hx : x < 0) : cutoffFirst L F G x = 0 := by
  have hc : x ∉ Icc 0 L := fun h => (not_le_of_gt hx) h.1
  have hl : x ∉ cutoffLayers L := by
    rintro (h|h)
    · linarith [h.1]
    · linarith [h.1]
  simp [cutoffFirst,smoothCutoff_zero L x hc,(smoothCutoff_derivatives_zero L x hl).1]

theorem cutoff_packets_derivatives (V : BoundedRealPotential) (E L : ℝ) (hL : 2 ≤ L)
    (F G : ℝ → ℂ)
    (hODE : ∀ᵐ x : ℝ, 0<x → HasDerivAt F (G x) x ∧
      HasDerivAt G (((V x:ℂ)-(E:ℂ))*F x) x) :
    (∀ᵐ x : ℝ, HasDerivAt (cutoffValue L F) (cutoffFirst L F G x) x) ∧
    (∀ᵐ x : ℝ, HasDerivAt (cutoffFirst L F G) (cutoffSecond V E L F G x) x) := by
  have ha : ∀ᵐ x : ℝ, x ≠ 0 := by
    rw [ae_iff]
    simp
  constructor
  · filter_upwards [hODE,ha] with x hx hne
    by_cases hpos : 0<x
    · have hχ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (smoothCutoff_hasDerivAt L x)
      convert (ContinuousLinearMap.mul ℝ ℂ).hasDerivAt_of_bilinear
        (fun _ => hχ) (fun _ => (hx hpos).1) using 1 <;>
        first | rfl | ((try dsimp [cutoffValue,cutoffFirst,Function.comp_apply]); ring)
    · have hn : x<0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
      have he : cutoffValue L F =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
        filter_upwards [gt_mem_nhds hn] with y hy
        simp [cutoffValue,smoothCutoff_zero L y (show y∉Icc 0 L from fun h => by linarith [h.1])]
      rw [cutoffFirst_zero_neg L hL F G x hn]
      exact (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq he
  · filter_upwards [hODE,ha] with x hx hne
    by_cases hpos : 0<x
    · have hχ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (smoothCutoff_hasDerivAt L x)
      have hχD := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (smoothCutoffD_hasDerivAt L x)
      convert ((ContinuousLinearMap.mul ℝ ℂ).hasDerivAt_of_bilinear
        (fun _ => hχD) (fun _ => (hx hpos).1)).add
        ((ContinuousLinearMap.mul ℝ ℂ).hasDerivAt_of_bilinear
          (fun _ => hχ) (fun _ => (hx hpos).2)) using 1
      · rfl
      · simp only [cutoffSecond,cutoffError,cutoffValue,Complex.ofRealCLM_apply,
          Function.comp_apply,ContinuousLinearMap.mul_apply']
        ring
    · have hn : x<0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
      have he : cutoffFirst L F G =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
        filter_upwards [gt_mem_nhds hn] with y hy
        exact cutoffFirst_zero_neg L hL F G y hy
      have hl : x ∉ cutoffLayers L := by rintro (h|h) <;> linarith [h.1]
      have hc : x ∉ Icc 0 L := fun h => by linarith [h.1]
      have hz : cutoffSecond V E L F G x=0 := by
        simp [cutoffSecond,cutoffError,cutoffValue,smoothCutoff_zero L x hc,
          (smoothCutoff_derivatives_zero L x hl).1,(smoothCutoff_derivatives_zero L x hl).2]
      rw [hz]
      exact (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq he

def cutoffPacket (L : ℝ) (F : ℝ → ℂ) (hF : Continuous F) : WholeLineL2 :=
  (cutoffValue_memLp L F hF).toLp (cutoffValue L F)

theorem coeFn_cutoffPacket (L : ℝ) (F : ℝ → ℂ) (hF : Continuous F) :
    cutoffPacket L F hF =ᵐ[volume] cutoffValue L F :=
  (cutoffValue_memLp L F hF).coeFn_toLp

/-- Actual operator-domain membership and the complete product-rule
residual, obtained by proving both distributional derivatives. -/
theorem cutoffPacket_domain_action (V : BoundedRealPotential) (E L : ℝ) (hL : 2 ≤ L)
    (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (hAF : ∀ a b, AbsolutelyContinuousOnInterval F a b)
    (hAG : ∀ a b, AbsolutelyContinuousOnInterval G a b)
    (hODE : ∀ᵐ x : ℝ, 0<x → HasDerivAt F (G x) x ∧
      HasDerivAt G (((V x:ℂ)-(E:ℂ))*F x) x) :
    ∃ hu : cutoffPacket L F hF ∈ (schrodinger V).domain,
      (schrodinger V ⟨cutoffPacket L F hF,hu⟩ - (E:ℂ) • cutoffPacket L F hF) =ᵐ[volume]
        cutoffError L F G := by
  let g := (cutoffFirst_memLp L F G hF hG).toLp (cutoffFirst L F G)
  let h := (cutoffSecond_memLp V E L F G hF hG).toLp (cutoffSecond V E L F G)
  have hd := cutoff_packets_derivatives V E L hL F G hODE
  have hug : HasWeakDerivative (cutoffPacket L F hF) g :=
    hasWeakDerivative_of_locally_ac _ _ (cutoffValue_memLp L F hF)
      (cutoffFirst_memLp L F G hF hG) (cutoffValue_locally_ac L F hAF) hd.1
  have hgh : HasWeakDerivative g h :=
    hasWeakDerivative_of_locally_ac _ _ (cutoffFirst_memLp L F G hF hG)
      (cutoffSecond_memLp V E L F G hF hG) (cutoffFirst_locally_ac L F G hAF hAG) hd.2
  let hu := schrodinger_mem_domain_of_weak V (cutoffPacket L F hF) g h hug hgh
  refine ⟨hu,?_⟩
  rw [schrodinger_action_of_weak V (cutoffPacket L F hF) g h hug hgh hu]
  filter_upwards [Lp.coeFn_sub (-h+V.operator (cutoffPacket L F hF)) ((E:ℂ) • cutoffPacket L F hF),
    Lp.coeFn_add (-h) (V.operator (cutoffPacket L F hF)), Lp.coeFn_neg h,
    V.coeFn_operator (cutoffPacket L F hF),
    (cutoffSecond_memLp V E L F G hF hG).coeFn_toLp,
    coeFn_cutoffPacket L F hF, Lp.coeFn_smul (E:ℂ) (cutoffPacket L F hF)]
    with x hsub hadd hneg hV hh hu' hsmul
  change h x = cutoffSecond V E L F G x at hh
  simp only [hsub,hadd,hneg,hV,hh,hu',hsmul,Pi.sub_apply,Pi.add_apply,
    Pi.neg_apply,Pi.smul_apply,smul_eq_mul,cutoffSecond]
  ring
end ACInstability.Floquet
