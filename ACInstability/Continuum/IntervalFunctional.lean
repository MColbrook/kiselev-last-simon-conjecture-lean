/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.BoundaryLiftTrace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The actual bounded `L²` interval-integral functional and its exact FTC on tests. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap ENNReal NNReal

namespace ACInstability.Continuum

theorem halfLineMeasure_Ioc_zero (x : ℝ≥0) :
    halfLineMeasure (Ioc (0:ℝ) x) ≠ ∞ := by
  change (volume.restrict (Ioi (0:ℝ))) (Ioc (0:ℝ) x) ≠ ∞
  rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr
    (show Ioc (0:ℝ) x ⊆ Ioi 0 from fun _ h => h.1),Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

theorem intervalIndicator_memLp (x : ℝ≥0) :
    MemLp ((Ioc (0:ℝ) x).indicator (fun _ => (1:ℂ))) 2 halfLineMeasure :=
  memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
    (Or.inr (halfLineMeasure_Ioc_zero x))

def intervalIndicator (x : ℝ≥0) : HalfLineL2 :=
  (intervalIndicator_memLp x).toLp ((Ioc (0:ℝ) x).indicator (fun _ => (1:ℂ)))

def intervalIntegralCLM (x : ℝ≥0) : HalfLineL2 →L[ℂ] ℂ := innerSL ℂ (intervalIndicator x)

theorem intervalIntegralCLM_apply_of_ae (x : ℝ≥0) (u : HalfLineL2) (f : ℝ → ℂ)
    (hf : (fun t => u t) =ᵐ[halfLineMeasure] f) :
    intervalIntegralCLM x u = ∫ t in (0:ℝ)..(x:ℝ), f t := by
  change ⟪intervalIndicator x,u⟫_ℂ = _
  rw [L2.inner_def]
  calc
    _ = ∫ t, (Ioc (0:ℝ) x).indicator f t ∂halfLineMeasure := by
      apply integral_congr_ae
      filter_upwards [(intervalIndicator_memLp x).coeFn_toLp,hf] with t ht hu
      change intervalIndicator x t = (Ioc (0:ℝ) x).indicator (fun _ => (1:ℂ)) t at ht
      rw [ht,hu]
      by_cases hmem : t ∈ Ioc (0:ℝ) x
      · simp [hmem]
      · simp [hmem]
    _ = ∫ t in Ioc (0:ℝ) x, f t ∂halfLineMeasure :=
      integral_indicator measurableSet_Ioc
    _ = ∫ t in Ioc (0:ℝ) x, f t := by
      change (∫ t, f t ∂((volume.restrict (Ioi (0:ℝ))).restrict (Ioc (0:ℝ) x))) = _
      rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr
        (show Ioc (0:ℝ) x ⊆ Ioi 0 from fun _ h => h.1)]
    _ = _ := (intervalIntegral.integral_of_le x.property).symm

theorem intervalIntegralCLM_apply (x : ℝ≥0) (u : HalfLineL2) :
    intervalIntegralCLM x u = ∫ t in (0:ℝ)..(x:ℝ), u t :=
  intervalIntegralCLM_apply_of_ae x u (fun t => u t) EventuallyEq.rfl

theorem intervalIntegralCLM_testDerivative (x : ℝ≥0) (φ : HalfLineTest) :
    intervalIntegralCLM x (testToL2 (testDerivative φ)) = φ x := by
  rw [intervalIntegralCLM_apply_of_ae x _ _ (coeFn_testToL2 (testDerivative φ))]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := (x:ℝ))
    (fun t _ => by
      rw [testDerivative_apply]
      exact (φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
    ((testDerivative φ).continuous.intervalIntegrable 0 x)
  have h0 : φ 0 = 0 := φ.zero_on_compl (not_lt.mpr le_rfl)
  simpa only [h0, sub_zero] using h

theorem intervalIntegralCLM_neg_boundaryLift (x : ℝ≥0) :
    intervalIntegralCLM x (-boundaryLift) = realExponential (-1) x - 1 := by
  have hf : (fun t => (-boundaryLift) t) =ᵐ[halfLineMeasure]
      (fun t => -realExponential (-1) t) := by
    filter_upwards [Lp.coeFn_neg boundaryLift,boundaryLift_coeFn] with t ht hφ
    simpa only [Pi.neg_apply,hφ] using ht
  rw [intervalIntegralCLM_apply_of_ae x _ _ hf]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := (x:ℝ))
    (fun t _ => by
      simpa only [Pi.neg_apply,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using
        realExponential_hasDerivAt (-1) t)
    (((realExponential_contDiff (-1)).continuous.neg).intervalIntegrable 0 x)
  simpa only [Pi.neg_apply,realExponential,mul_zero,Real.exp_zero,Complex.ofReal_one] using h

end ACInstability.Continuum
