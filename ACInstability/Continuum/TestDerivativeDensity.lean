/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.TestDerivative

/-!
# Density of the actual half-line differential domain

The proof uses Mathlib's fundamental lemma for distributions on an open set:
a locally integrable function annihilating all compactly supported smooth
test functions is zero almost everywhere. It applies to the actual `L²`
representatives and the true test-function embedding defined previously.
-/

@[expose] public noncomputable section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace LinearPMap Distributions ContDiff

namespace ACInstability.Continuum

/-- Smooth functions compactly supported strictly inside `(0,∞)` are dense in
the actual complex half-line `L²`, with no regularity assumption on an `L²` vector. -/
theorem testToL2_dense : Dense (LinearMap.range testToL2 : Set HalfLineL2) := by
  apply dense_iff_orthogonal_eq_bot.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  have hloc : LocallyIntegrableOn (fun x => u x) (Set.Ioi (0 : ℝ)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp u).locallyIntegrable (by norm_num))
  have hz : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioi (0 : ℝ) → u x = 0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi hloc
    intro g hg hgcomp hgsupp
    let gr : TestFunction halfLineOpen ℝ ⊤ := ⟨g, hg, hgcomp, hgsupp⟩
    let gc : HalfLineTest := TestFunction.postcompCLM Complex.ofRealCLM gr
    have hig : ⟪testToL2 gc, u⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ _).mp hu
        (testToL2 gc) (LinearMap.mem_range_self testToL2 gc))
    have hlocal : (∫ x, g x • u x ∂halfLineMeasure) = 0 := by
      rw [← hig, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coeFn_testToL2 gc] with x hgc
      rw [hgc]
      change g x • u x = ⟪(g x : ℂ), u x⟫_ℂ
      simp only [RCLike.inner_apply, Complex.conj_ofReal,
        RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal, mul_comm]
    change (∫ x in Set.Ioi (0 : ℝ), g x • u x) = 0 at hlocal
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)] at hlocal
    · exact hlocal
    · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (hgsupp h))
      rw [hgx, zero_smul]
  apply Lp.ext
  have hz' : ∀ᵐ x ∂halfLineMeasure, u x = 0 :=
    (ae_restrict_iff' measurableSet_Ioi).mpr hz
  filter_upwards [hz', Lp.coeFn_zero ℂ 2 halfLineMeasure] with x hx hzero
  exact hx.trans hzero.symm

/-- The concrete test derivative is densely defined. -/
theorem testDerivativePMap_dense : HasDenseDomain testDerivativePMap := testToL2_dense

end ACInstability.Continuum
