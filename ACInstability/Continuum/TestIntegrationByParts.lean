/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.TestDerivativeDensity

/-!
# Integration by parts for the concrete half-line derivative

The source functions are smooth and compactly supported strictly inside the
open half-line. Therefore the integration-by-parts identity has no boundary
term. This proves skew symmetry of the actual differential operator, and
allows its closed graph to define the zero-boundary first Sobolev domain.
-/

@[expose] public noncomputable section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace LinearPMap Distributions ContDiff

namespace ACInstability.Continuum

private def complexInnerBilin : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap

private theorem complexInnerBilin_apply (z w : ℂ) :
    complexInnerBilin z w = ⟪z, w⟫_ℂ := by
  simp [complexInnerBilin, RCLike.inner_apply, mul_comm]

/-- The `L²` test-function inner product equals its usual integral on the real
line, because both functions vanish outside the positive half-line. -/
theorem inner_testToL2_eq_integral (f g : HalfLineTest) :
    ⟪testToL2 f, testToL2 g⟫_ℂ = ∫ x : ℝ, ⟪f x, g x⟫_ℂ := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, ⟪f x, g x⟫_ℂ ∂halfLineMeasure := by
      apply integral_congr_ae
      filter_upwards [coeFn_testToL2 f, coeFn_testToL2 g] with x hf hg
      rw [hf, hg]
    _ = _ := by
      change (∫ x in Set.Ioi (0 : ℝ), ⟪f x, g x⟫_ℂ) = _
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hfx : f x = 0 := f.zero_on_compl hx
      rw [hfx, inner_zero_left]

/-- Integration by parts with the ordinary test-function derivative. -/
theorem inner_testDerivative_eq_neg (f g : HalfLineTest) :
    ⟪testToL2 (testDerivative f), testToL2 g⟫_ℂ =
      - ⟪testToL2 f, testToL2 (testDerivative g)⟫_ℂ := by
  have hfg : Integrable (fun x => complexInnerBilin (f x) ((testDerivative g) x)) :=
    f.integrable_bilin complexInnerBilin
      ((testDerivative g).continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi)
  have hdfg : Integrable (fun x => complexInnerBilin ((testDerivative f) x) (g x)) :=
    (testDerivative f).integrable_bilin complexInnerBilin
      (g.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi)
  have hfg0 : Integrable (fun x => complexInnerBilin (f x) (g x)) :=
    f.integrable_bilin complexInnerBilin
      (g.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi)
  have hparts := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := complexInnerBilin) (u := (f : ℝ → ℂ)) (v := (g : ℝ → ℂ))
    (u' := fun x => testDerivative f x) (v' := fun x => testDerivative g x)
    (fun x _ => by
      rw [testDerivative_apply]
      exact (f.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
    (fun x _ => by
      rw [testDerivative_apply]
      exact (g.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
    hfg hdfg hfg0
  rw [inner_testToL2_eq_integral, inner_testToL2_eq_integral]
  simp only [complexInnerBilin_apply] at hparts
  exact (neg_eq_iff_eq_neg).mp hparts.symm

/-- Skew symmetry on the genuine dense test domain. -/
theorem testDerivativePMap_formalAdjoint :
    testDerivativePMap.IsFormalAdjoint (-testDerivativePMap) := by
  intro u v
  obtain ⟨f, hf⟩ := u.2
  obtain ⟨g, hg⟩ := v.2
  have hu : u = ⟨testToL2 f, testToL2_mem_testDerivative_domain f⟩ := Subtype.ext hf.symm
  have hv : v = ⟨testToL2 g, testToL2_mem_testDerivative_domain g⟩ := Subtype.ext hg.symm
  subst hu hv
  rw [LinearPMap.neg_apply, inner_neg_right, testDerivativePMap_apply,
    testDerivativePMap_apply]
  exact inner_testDerivative_eq_neg f g

end ACInstability.Continuum
