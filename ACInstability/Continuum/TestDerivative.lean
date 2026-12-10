/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Operators.Continuum
public import ACInstability.Continuum.UnboundedBasic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The actual derivative on compactly supported half-line test functions

The initial differential operator is constructed on the images in
`L²((0,∞))` of smooth complex functions compactly supported inside `(0,∞)`.
The derivative is Mathlib's ordinary real derivative, not an arbitrary map.
Its graph closure will supply the Dirichlet first-order Sobolev domain.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace LinearPMap Distributions ContDiff

namespace ACInstability.Continuum

/-- The open spatial half-line, used as the support domain of test functions. -/
def halfLineOpen : Opens ℝ := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩

/-- Smooth complex test functions compactly supported strictly inside the half-line. -/
abbrev HalfLineTest := TestFunction halfLineOpen ℂ ⊤

theorem test_memLp (f : HalfLineTest) : MemLp (fun x => f x) 2 halfLineMeasure :=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

/-- The canonical complex-linear injection of test functions into the actual half-line `L²`. -/
def testToL2 : HalfLineTest →ₗ[ℂ] HalfLineL2 where
  toFun f := (test_memLp f).toLp f
  map_add' f g := by
    change (test_memLp (f+g)).toLp (fun x => (f+g) x) =
      (test_memLp f).toLp f + (test_memLp g).toLp g
    apply Lp.ext
    filter_upwards [(test_memLp (f+g)).coeFn_toLp,
      (test_memLp f).coeFn_toLp, (test_memLp g).coeFn_toLp,
      Lp.coeFn_add ((test_memLp f).toLp f) ((test_memLp g).toLp g)] with x hfg hf hg hsum
    rw [hfg, hsum]
    change f x + g x = _
    rw [Pi.add_apply, hf, hg]
  map_smul' c f := by
    change (test_memLp (c • f)).toLp (c • f) = c • (test_memLp f).toLp f
    apply Lp.ext
    filter_upwards [(test_memLp (c • f)).coeFn_toLp,
      (test_memLp f).coeFn_toLp,
      Lp.coeFn_smul c ((test_memLp f).toLp f)] with x hcf hf hsum
    rw [hcf, hsum]
    change c • f x = _
    rw [Pi.smul_apply, hf]

theorem coeFn_testToL2 (f : HalfLineTest) : testToL2 f =ᵐ[halfLineMeasure] f :=
  (test_memLp f).coeFn_toLp

/-- Test functions have no quotient ambiguity: equality almost everywhere on
the positive half-line, together with zero support outside it, implies equality. -/
theorem testToL2_injective : Function.Injective testToL2 := by
  intro f g h
  have hfg : (f : ℝ → ℂ) =ᵐ[halfLineMeasure] g := by
    filter_upwards [coeFn_testToL2 f, coeFn_testToL2 g] with x hf hg
    rw [← hf, ← hg, h]
  have hpos : Set.EqOn (f : ℝ → ℂ) g (Set.Ioi (0 : ℝ)) :=
    Measure.eqOn_open_of_ae_eq hfg isOpen_Ioi
      f.continuous.continuousOn g.continuous.continuousOn
  apply TestFunction.ext
  intro x
  by_cases hx : 0 < x
  · exact hpos hx
  · have hxf : f x = 0 := f.zero_on_compl (show x ∈ (halfLineOpen : Set ℝ)ᶜ from hx)
    have hxg : g x = 0 := g.zero_on_compl (show x ∈ (halfLineOpen : Set ℝ)ᶜ from hx)
    exact hxf.trans hxg.symm

/-- Ordinary differentiation on half-line test functions, bundled as a continuous linear map. -/
def testDerivative : HalfLineTest →L[ℂ] HalfLineTest := TestFunction.lineDerivCLM ℂ (1 : ℝ)

theorem testDerivative_apply (f : HalfLineTest) (x : ℝ) :
    testDerivative f x = deriv f x := by
  rw [testDerivative, TestFunction.lineDerivCLM_apply_of_le (by simp)]
  rw [(f.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
    fderiv_apply_one_eq_deriv]

/-- The derivative on the dense test-function image, as a genuine partial linear map. -/
def testDerivativePMap : HalfLineL2 →ₗ.[ℂ] HalfLineL2 where
  domain := LinearMap.range testToL2
  toFun := testToL2.comp (testDerivative.toLinearMap.comp
    (LinearEquiv.ofInjective testToL2 testToL2_injective).symm.toLinearMap)

theorem testToL2_mem_testDerivative_domain (f : HalfLineTest) :
    testToL2 f ∈ testDerivativePMap.domain :=
  LinearMap.mem_range_self testToL2 f

/-- On each actual test function the partial map acts by its ordinary derivative. -/
theorem testDerivativePMap_apply (f : HalfLineTest) :
    testDerivativePMap ⟨testToL2 f, testToL2_mem_testDerivative_domain f⟩ =
      testToL2 (testDerivative f) := by
  change testToL2 (testDerivative
    ((LinearEquiv.ofInjective testToL2 testToL2_injective).symm
      ((LinearEquiv.ofInjective testToL2 testToL2_injective) f))) = _
  rw [LinearEquiv.symm_apply_apply]

end ACInstability.Continuum
