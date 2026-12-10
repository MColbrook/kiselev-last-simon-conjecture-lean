/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.BoundaryLiftTrace
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Extend

/-! Actual uniform one-dimensional Sobolev bounds on the dense test graph. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap ContDiff

namespace ACInstability.Continuum

theorem test_norm_sq_integrable (φ : HalfLineTest) :
    Integrable (fun x : ℝ => ‖φ x‖^2) volume :=
  (memLp_two_iff_integrable_sq_norm φ.continuous.aestronglyMeasurable).mp
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)

theorem integral_test_norm_sq (φ : HalfLineTest) :
    (∫ x : ℝ, ‖φ x‖^2) = ‖testToL2 φ‖^2 := by
  symm
  rw [halfLineL2_norm_sq]
  calc
    (∫ x, ‖testToL2 φ x‖^2 ∂halfLineMeasure) =
        ∫ x, ‖φ x‖^2 ∂halfLineMeasure := by
      apply integral_congr_ae
      filter_upwards [coeFn_testToL2 φ] with x hx
      rw [hx]
    _ = _ := by
      change (∫ x in Ioi (0:ℝ), ‖φ x‖^2) = _
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hφ : φ x = 0 := φ.zero_on_compl hx
      simp [hφ]

/-- A bound for the actual point value, uniform over the entire half-line
and in fact valid on the zero extension to the real line. -/
theorem test_pointwise_norm_sq_le (φ : HalfLineTest) (x : ℝ) :
    ‖φ x‖^2 ≤ ‖testToL2 φ‖^2 + ‖testToL2 (testDerivative φ)‖^2 := by
  let F : ℝ → ℂ := fun t => ⟪φ t,φ t⟫_ℂ
  have hF : ContDiff ℝ 1 F := (φ.contDiff.inner ℂ φ.contDiff).of_le (by simp)
  have hs : Function.support F ⊆ tsupport φ := by
    intro t ht
    apply subset_tsupport φ
    intro hz
    exact ht (by simp [F, hz])
  have hcomp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport hs
  have hb (t : ℝ) : ‖deriv F t‖ ≤ ‖φ t‖^2 + ‖testDerivative φ t‖^2 := by
    have hd : HasDerivAt φ (testDerivative φ t) t := by
      rw [testDerivative_apply]
      exact (φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    rw [(hd.inner ℂ hd).deriv]
    calc
      ‖⟪φ t,testDerivative φ t⟫_ℂ + ⟪testDerivative φ t,φ t⟫_ℂ‖ ≤
          ‖⟪φ t,testDerivative φ t⟫_ℂ‖ + ‖⟪testDerivative φ t,φ t⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖φ t‖*‖testDerivative φ t‖ + ‖testDerivative φ t‖*‖φ t‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖φ t‖^2 + ‖testDerivative φ t‖^2 := by
        nlinarith [sq_nonneg (‖φ t‖-‖testDerivative φ t‖)]
  have hFd : Integrable (fun t => ‖deriv F t‖) volume :=
    ((hF.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcomp.deriv).norm
  have hG : Integrable (fun t : ℝ => ‖φ t‖^2 + ‖testDerivative φ t‖^2) volume :=
    (test_norm_sq_integrable φ).add (test_norm_sq_integrable (testDerivative φ))
  have hval : ‖φ x‖^2 = ‖∫ t in Iic x, deriv F t‖ := by
    rw [HasCompactSupport.integral_Iic_deriv_eq hF hcomp x]
    change ‖φ x‖^2 = ‖⟪φ x,φ x⟫_ℂ‖
    rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]
  calc
    ‖φ x‖^2 = ‖∫ t in Iic x, deriv F t‖ := hval
    _ ≤ ∫ t in Iic x, ‖deriv F t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Iic x, ‖φ t‖^2 + ‖testDerivative φ t‖^2 :=
      integral_mono_ae hFd.integrableOn hG.integrableOn (Eventually.of_forall hb)
    _ ≤ ∫ t : ℝ, ‖φ t‖^2 + ‖testDerivative φ t‖^2 :=
      setIntegral_le_integral hG (Eventually.of_forall fun t => by positivity)
    _ = ‖testToL2 φ‖^2 + ‖testToL2 (testDerivative φ)‖^2 := by
      rw [integral_add (test_norm_sq_integrable φ) (test_norm_sq_integrable (testDerivative φ)),
        integral_test_norm_sq, integral_test_norm_sq]

theorem test_boundedContinuous_norm_le (φ : HalfLineTest) :
    ‖TestFunction.toBoundedContinuousFunctionCLM ℂ φ‖ ≤
      ‖testToL2 φ‖ + ‖testToL2 (testDerivative φ)‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  change ‖φ x‖ ≤ _
  have h := test_pointwise_norm_sq_le φ x
  nlinarith [norm_nonneg (φ x), norm_nonneg (testToL2 φ),
    norm_nonneg (testToL2 (testDerivative φ)),
    mul_nonneg (norm_nonneg (testToL2 φ)) (norm_nonneg (testToL2 (testDerivative φ)))]

end ACInstability.Continuum
