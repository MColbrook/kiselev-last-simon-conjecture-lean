/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Topology.Order.Compact

/-! Smooth compact cutoffs with two transition layers of length one.
The transition is the actual Mathlib construction by Sébastien Gouëzel and
Yury Kudryashov. All derivative constants are uniform in the packet length.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ACInstability.Floquet

def cutoffStepD : ℝ → ℝ := deriv Real.smoothTransition
def cutoffStepDD : ℝ → ℝ := deriv cutoffStepD

theorem cutoffStepD_smooth : ContDiff ℝ ∞ cutoffStepD :=
  (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2

theorem cutoffStepDD_smooth : ContDiff ℝ ∞ cutoffStepDD :=
  (contDiff_infty_iff_deriv.mp cutoffStepD_smooth).2

theorem cutoffStepD_zero (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) : cutoffStepD x = 0 := by
  rcases not_and_or.mp hx with hx | hx
  · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds (lt_of_not_ge hx)] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    simpa [cutoffStepD] using h.deriv_eq
  · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [lt_mem_nhds (lt_of_not_ge hx)] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    simpa [cutoffStepD] using h.deriv_eq

theorem cutoffStepD_support : tsupport cutoffStepD ⊆ Icc (0:ℝ) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hn
  exact hx (cutoffStepD_zero x hn)

theorem cutoffStepDD_zero (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) : cutoffStepDD x = 0 :=
  deriv_of_notMem_tsupport (fun h => hx (cutoffStepD_support h))

theorem cutoff_step_bounds : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    (∀ x, |cutoffStepD x| ≤ A) ∧ (∀ x, |cutoffStepDD x| ≤ B) := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    cutoffStepD_smooth.continuous.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    cutoffStepDD_smooth.continuous.continuousOn
  refine ⟨|A|,|B|,abs_nonneg _,abs_nonneg _,?_,?_⟩
  · intro x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · exact (hA x hx).trans (le_abs_self _)
    · simp [cutoffStepD_zero x hx]
  · intro x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · exact (hB x hx).trans (le_abs_self _)
    · simp [cutoffStepDD_zero x hx]

def smoothCutoff (L x : ℝ) : ℝ :=
  Real.smoothTransition x * Real.smoothTransition (L-x)

def smoothCutoffD (L x : ℝ) : ℝ :=
  cutoffStepD x * Real.smoothTransition (L-x) -
    Real.smoothTransition x * cutoffStepD (L-x)

def smoothCutoffDD (L x : ℝ) : ℝ :=
  cutoffStepDD x * Real.smoothTransition (L-x) -
    2 * cutoffStepD x * cutoffStepD (L-x) +
    Real.smoothTransition x * cutoffStepDD (L-x)

theorem smoothCutoff_smooth (L : ℝ) : ContDiff ℝ ∞ (smoothCutoff L) := by
  exact Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem smoothCutoffD_smooth (L : ℝ) : ContDiff ℝ ∞ (smoothCutoffD L) := by
  exact (cutoffStepD_smooth.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).sub
    (Real.smoothTransition.contDiff.mul
      (cutoffStepD_smooth.comp (contDiff_const.sub contDiff_id)))

theorem smoothCutoffDD_smooth (L : ℝ) : ContDiff ℝ ∞ (smoothCutoffDD L) := by
  exact ((cutoffStepDD_smooth.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).sub
    ((contDiff_const.mul cutoffStepD_smooth).mul
      (cutoffStepD_smooth.comp (contDiff_const.sub contDiff_id)))).add
    (Real.smoothTransition.contDiff.mul
      (cutoffStepDD_smooth.comp (contDiff_const.sub contDiff_id)))

theorem smoothCutoff_hasDerivAt (L x : ℝ) :
    HasDerivAt (smoothCutoff L) (smoothCutoffD L x) x := by
  have hs (x : ℝ) : HasDerivAt Real.smoothTransition (cutoffStepD x) x :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ _).differentiable (by simp)).differentiableAt.hasDerivAt
  convert (hs x).mul ((hs (L-x)).comp x ((hasDerivAt_id x).const_sub L)) using 1 <;>
    first | rfl | ((try dsimp [smoothCutoff,smoothCutoffD,Function.comp_apply]); ring)

theorem smoothCutoffD_hasDerivAt (L x : ℝ) :
    HasDerivAt (smoothCutoffD L) (smoothCutoffDD L x) x := by
  have hs (x : ℝ) : HasDerivAt Real.smoothTransition (cutoffStepD x) x :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ _).differentiable (by simp)).differentiableAt.hasDerivAt
  have hd (x : ℝ) : HasDerivAt cutoffStepD (cutoffStepDD x) x :=
    (cutoffStepD_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
  convert ((hd x).mul ((hs (L-x)).comp x ((hasDerivAt_id x).const_sub L))).sub
    ((hs x).mul ((hd (L-x)).comp x ((hasDerivAt_id x).const_sub L))) using 1 <;>
    first | rfl | ((try dsimp [smoothCutoffD,smoothCutoffDD,Function.comp_apply]); ring)

theorem smoothCutoff_bounds (L x : ℝ) : 0 ≤ smoothCutoff L x ∧ smoothCutoff L x ≤ 1 := by
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)

theorem smoothCutoff_zero (L x : ℝ) (hx : x ∉ Icc 0 L) : smoothCutoff L x = 0 := by
  rcases not_and_or.mp hx with hx | hx
  · simp [smoothCutoff,Real.smoothTransition.zero_of_nonpos (le_of_not_ge hx)]
  · have h : L-x ≤ 0 := by linarith [lt_of_not_ge hx]
    simp [smoothCutoff,Real.smoothTransition.zero_of_nonpos h]

theorem smoothCutoff_one (L x : ℝ) (hx : x ∈ Icc 1 (L-1)) : smoothCutoff L x = 1 := by
  simp [smoothCutoff,Real.smoothTransition.one_of_one_le hx.1,
    Real.smoothTransition.one_of_one_le (show 1 ≤ L-x by linarith [hx.2])]

theorem smoothCutoff_support (L : ℝ) : tsupport (smoothCutoff L) ⊆ Icc 0 L := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hn
  exact hx (smoothCutoff_zero L x hn)

theorem smoothCutoff_compact (L : ℝ) : HasCompactSupport (smoothCutoff L) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (smoothCutoff_support L)

theorem smoothCutoffD_compact (L : ℝ) : HasCompactSupport (smoothCutoffD L) := by
  have h : deriv (smoothCutoff L) = smoothCutoffD L :=
    funext (fun x => (smoothCutoff_hasDerivAt L x).deriv)
  exact h ▸ (smoothCutoff_compact L).deriv

theorem smoothCutoffDD_compact (L : ℝ) : HasCompactSupport (smoothCutoffDD L) := by
  have h : deriv (smoothCutoffD L) = smoothCutoffDD L :=
    funext (fun x => (smoothCutoffD_hasDerivAt L x).deriv)
  exact h ▸ (smoothCutoffD_compact L).deriv

def cutoffLayers (L : ℝ) : Set ℝ := Icc 0 1 ∪ Icc (L-1) L

theorem smoothCutoff_derivatives_zero (L x : ℝ) (hx : x ∉ cutoffLayers L) :
    smoothCutoffD L x = 0 ∧ smoothCutoffDD L x = 0 := by
  have hleft : x ∉ Icc (0:ℝ) 1 := fun h => hx (Or.inl h)
  have hright : L-x ∉ Icc (0:ℝ) 1 := by
    intro h
    exact hx (Or.inr ⟨by linarith [h.2],by linarith [h.1]⟩)
  simp [smoothCutoffD,smoothCutoffDD,cutoffStepD_zero x hleft,
    cutoffStepD_zero (L-x) hright,cutoffStepDD_zero x hleft,
    cutoffStepDD_zero (L-x) hright]

theorem smoothCutoff_uniform_derivative_bounds : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ L x, |smoothCutoffD L x| ≤ A ∧ |smoothCutoffDD L x| ≤ B := by
  obtain ⟨A,B,hA,hB,hd,hdd⟩ := cutoff_step_bounds
  have hs (x : ℝ) : |Real.smoothTransition x| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  refine ⟨2*A,2*B+2*A^2,by positivity,by positivity,?_⟩
  intro L x
  constructor
  · calc
      _ ≤ |cutoffStepD x| * |Real.smoothTransition (L-x)|+
          |Real.smoothTransition x| * |cutoffStepD (L-x)| := by
        simpa [smoothCutoffD,abs_mul] using abs_sub
          (cutoffStepD x * Real.smoothTransition (L-x))
          (Real.smoothTransition x * cutoffStepD (L-x))
      _ ≤ A*1+1*A := add_le_add (mul_le_mul (hd x) (hs _) (abs_nonneg _) hA)
        (mul_le_mul (hs _) (hd _) (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  · calc
      _ ≤ |cutoffStepDD x| * |Real.smoothTransition (L-x)|+
          2*|cutoffStepD x| * |cutoffStepD (L-x)|+
          |Real.smoothTransition x| * |cutoffStepDD (L-x)| := by
        have h := (abs_add_le
          (cutoffStepDD x * Real.smoothTransition (L-x)-2*cutoffStepD x*cutoffStepD (L-x))
          (Real.smoothTransition x * cutoffStepDD (L-x))).trans
          (add_le_add (abs_sub _ _) le_rfl)
        simpa [smoothCutoffDD,abs_mul] using h
      _ ≤ B*1+2*A*A+1*B := by
        apply add_le_add
        · apply add_le_add
          · exact mul_le_mul (hdd _) (hs _) (abs_nonneg _) hB
          · exact mul_le_mul (mul_le_mul_of_nonneg_left (hd _) (by norm_num)) (hd _)
              (abs_nonneg _) (by positivity)
        · exact mul_le_mul (hs _) (hdd _) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
end ACInstability.Floquet
