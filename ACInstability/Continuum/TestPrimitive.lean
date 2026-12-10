/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.WeakSobolev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Topology.Order.Bornology

/-!
Primitives of mean-zero test functions stay compactly supported inside the
positive half-line. This supplies the distributional constant lemma needed
for genuine one-dimensional Sobolev boundary traces.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff InnerProductSpace

namespace ACInstability.Continuum

theorem test_zero_on_left_neighborhood (φ : HalfLineTest) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ≤ a, φ x = 0 := by
  have h0 : (0:ℝ) ∉ tsupport φ := fun h => (lt_irrefl (0:ℝ)) (φ.tsupport_subset h)
  have hn : ∀ᶠ x in 𝓝 (0:ℝ), φ x = 0 :=
    notMem_tsupport_iff_eventuallyEq.mp h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ/2, by linarith, fun x hx => ?_⟩
  by_cases hpos : 0 < x
  · apply hball
    change dist x 0 < δ
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hpos]
    linarith
  · exact φ.zero_on_compl (show x ∈ (halfLineOpen : Set ℝ)ᶜ from hpos)

/-- Every mean-zero test function is the ordinary derivative of a test
function on the same open half-line. -/
theorem exists_testPrimitive_of_integral_zero (φ : HalfLineTest)
    (hmean : ∫ x : ℝ, φ x = 0) :
    ∃ ψ : HalfLineTest, testDerivative ψ = φ := by
  let P : ℝ → ℂ := fun x => ∫ t in (0:ℝ)..x, φ t
  have hder (x : ℝ) : HasDerivAt P (φ x) x :=
    (φ.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hderiv : deriv P = φ := funext fun x => (hder x).deriv
  have hcd : ContDiff ℝ ∞ P := by
    apply contDiff_infty_iff_deriv.mpr
    exact ⟨fun x => (hder x).differentiableAt, hderiv.symm ▸ φ.contDiff⟩
  obtain ⟨a, ha, hleft⟩ := test_zero_on_left_neighborhood φ
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.bddAbove
  have hPl (x : ℝ) (hx : x ≤ a) : P x = 0 := by
    change (∫ t in (0:ℝ)..x, φ t) = 0
    calc
      (∫ t in (0:ℝ)..x, φ t) = ∫ _t in (0:ℝ)..x, (0:ℂ) :=
        intervalIntegral.integral_congr fun t ht =>
          hleft t (ht.2.trans (max_le ha.le hx))
      _ = 0 := by simp
  have hPr (x : ℝ) (hx : R ≤ x) : P x = 0 := by
    change (∫ t in (0:ℝ)..x, φ t) = 0
    rw [intervalIntegral.integral_eq_integral_of_support_subset (fun t ht =>
      ⟨φ.tsupport_subset (subset_tsupport φ ht), (hR (subset_tsupport φ ht)).trans hx⟩)]
    exact hmean
  have hsupp : tsupport P ⊆ Icc a R := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    exact ⟨le_of_not_gt (fun h => hx (hPl x h.le)),
      le_of_not_gt (fun h => hx (hPr x h.le))⟩
  have hcomp : HasCompactSupport P :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport P) hsupp
  let ψ : HalfLineTest := ⟨P, hcd, hcomp,
    fun x hx => ha.trans_le (hsupp hx).1⟩
  refine ⟨ψ, TestFunction.ext fun x => ?_⟩
  rw [testDerivative_apply]
  exact (hder x).deriv

/-- A fixed real smooth bump with integral one and support away from `0`. -/
def boundaryTestBump : ContDiffBump (1:ℝ) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

def boundaryRealTest : TestFunction halfLineOpen ℝ ⊤ where
  toFun := boundaryTestBump.normed volume
  contDiff' := boundaryTestBump.contDiff_normed
  hasCompactSupport' := boundaryTestBump.hasCompactSupport_normed
  tsupport_subset' := by
    rw [boundaryTestBump.tsupport_normed_eq]
    intro x hx
    change 0 < x
    change dist x 1 ≤ (1/2:ℝ) at hx
    rw [Real.dist_eq, abs_le] at hx
    linarith [hx.1]

def boundaryTest : HalfLineTest :=
  TestFunction.postcompCLM Complex.ofRealCLM boundaryRealTest

theorem boundaryTest_integral : ∫ x : ℝ, boundaryTest x = 1 := by
  change (∫ x : ℝ, (boundaryTestBump.normed volume x : ℂ)) = 1
  rw [integral_complex_ofReal, boundaryTestBump.integral_normed]
  rfl

end ACInstability.Continuum
