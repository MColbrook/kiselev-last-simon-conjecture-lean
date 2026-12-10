/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.WeakODE
public import ACInstability.Continuum.Forms

/-!
The explicit actual `L²` boundary lift `exp(-x)`, its weak derivatives,
and its exact square norm `1/2`. This is the non-Dirichlet lift used to
construct the genuine Weyl solution from the Dirichlet resolvent.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace ACInstability.Continuum

theorem realExponential_norm_sq (r x : ℝ) :
    ‖realExponential r x‖^2 = Real.exp ((2*r)*x) := by
  simp only [realExponential, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos (r*x))]
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem realExponential_memLp (r : ℝ) (hr : r < 0) :
    MemLp (realExponential r) 2 halfLineMeasure := by
  apply (memLp_two_iff_integrable_sq_norm
    (realExponential_contDiff r).continuous.aestronglyMeasurable).mpr
  simp only [realExponential_norm_sq]
  exact integrableOn_exp_mul_Ioi (by linarith : 2*r < 0) 0

private def liftInnerBilin : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap

private theorem liftInnerBilin_apply (z w : ℂ) : liftInnerBilin z w = ⟪z,w⟫_ℂ := by
  simp [liftInnerBilin, RCLike.inner_apply, mul_comm]

theorem inner_toLp_test_right (f : ℝ → ℂ) (hf : MemLp f 2 halfLineMeasure)
    (φ : HalfLineTest) :
    ⟪hf.toLp f, testToL2 φ⟫_ℂ = ∫ x : ℝ, ⟪f x,φ x⟫_ℂ := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, ⟪f x,φ x⟫_ℂ ∂halfLineMeasure := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, coeFn_testToL2 φ] with x hx hφ
      rw [hx, hφ]
    _ = _ := by
      change (∫ x in Ioi (0:ℝ), ⟪f x,φ x⟫_ℂ) = _
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hφ : φ x = 0 := φ.zero_on_compl hx
      rw [hφ, inner_zero_right]

/-- A genuine global smooth ODE with both functions in half-line `L²`
gives the distributional derivative of the actual quotient classes. -/
theorem toLp_hasWeakDerivative {f g : ℝ → ℂ}
    (hf : MemLp f 2 halfLineMeasure) (hg : MemLp g 2 halfLineMeasure)
    (hder : ∀ x : ℝ, HasDerivAt f (g x) x) :
    HasWeakDerivative (hf.toLp f) (hg.toLp g) := by
  have hlocf : LocallyIntegrableOn f (Ioi (0:ℝ)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num))
  have hlocg : LocallyIntegrableOn g (Ioi (0:ℝ)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable (by norm_num))
  intro φ
  have hfg : Integrable (fun x => liftInnerBilin (f x) (testDerivative φ x)) :=
    (testDerivative φ).integrable_bilin liftInnerBilin.flip hlocf
  have hgφ : Integrable (fun x => liftInnerBilin (g x) (φ x)) :=
    φ.integrable_bilin liftInnerBilin.flip hlocg
  have hfφ : Integrable (fun x => liftInnerBilin (f x) (φ x)) :=
    φ.integrable_bilin liftInnerBilin.flip hlocf
  have hparts := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := liftInnerBilin) (u := f) (v := (φ : ℝ → ℂ))
    (u' := g) (v' := fun x => testDerivative φ x)
    (fun x _ => hder x)
    (fun x _ => by
      rw [testDerivative_apply]
      exact (φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
    hfg hgφ hfφ
  rw [inner_toLp_test_right, inner_toLp_test_right]
  simpa only [liftInnerBilin_apply] using hparts

def boundaryLift : HalfLineL2 :=
  (realExponential_memLp (-1) (by norm_num)).toLp (realExponential (-1))

theorem boundaryLift_coeFn :
    boundaryLift =ᵐ[halfLineMeasure] realExponential (-1) :=
  (realExponential_memLp (-1) (by norm_num)).coeFn_toLp

theorem boundaryLift_hasWeakDerivative : HasWeakDerivative boundaryLift (-boundaryLift) := by
  let hf := realExponential_memLp (-1) (by norm_num)
  change HasWeakDerivative (hf.toLp (realExponential (-1)))
    (-(hf.toLp (realExponential (-1))))
  rw [← MemLp.toLp_neg hf]
  apply toLp_hasWeakDerivative hf hf.neg
  intro x
  simpa only [Pi.neg_apply, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] using
    realExponential_hasDerivAt (-1) x

theorem boundaryLift_mem_H1 : boundaryLift ∈ sobolevH1 :=
  (mem_sobolevH1_iff boundaryLift).mpr ⟨-boundaryLift, boundaryLift_hasWeakDerivative⟩

theorem maximalDerivative_boundaryLift :
    maximalDerivative ⟨boundaryLift,boundaryLift_mem_H1⟩ = -boundaryLift :=
  (hasWeakDerivative_iff boundaryLift (-boundaryLift)).mp boundaryLift_hasWeakDerivative |>.2

theorem boundaryLift_mem_H2 : boundaryLift ∈ sobolevH2 :=
  (mem_sobolevH2_iff boundaryLift).mpr ⟨-boundaryLift, boundaryLift,
    boundaryLift_hasWeakDerivative,
    by simpa using boundaryLift_hasWeakDerivative.smul (-1)⟩

theorem boundaryLift_norm_sq : ‖boundaryLift‖^2 = (1/2:ℝ) := by
  rw [halfLineL2_norm_sq]
  calc
    (∫ x, ‖boundaryLift x‖^2 ∂halfLineMeasure) =
        ∫ x, Real.exp ((-2)*x) ∂halfLineMeasure := by
      apply integral_congr_ae
      filter_upwards [boundaryLift_coeFn] with x hx
      rw [hx, realExponential_norm_sq]
      norm_num
    _ = (1/2:ℝ) := by
      change (∫ x in Ioi (0:ℝ), Real.exp ((-2)*x)) = (1/2:ℝ)
      rw [integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) 0]
      norm_num

theorem boundaryLift_ne_zero : boundaryLift ≠ 0 := by
  intro hz
  have h := boundaryLift_norm_sq
  rw [hz, norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0)] at h
  norm_num at h

end ACInstability.Continuum
