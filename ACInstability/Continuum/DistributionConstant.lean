/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.TestPrimitive

/-!
An actual locally integrable function with distributional derivative zero
on `(0,∞)` is constant almost everywhere. The proof uses the mean-zero
test primitive and Mathlib's fundamental lemma for distributions.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff InnerProductSpace

namespace ACInstability.Continuum

theorem locallyIntegrable_mul_test_integrable {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi (0:ℝ)) volume) (φ : HalfLineTest) :
    Integrable (fun x => f x * φ x) volume := by
  have hlocal := (hf.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport).mul_continuousOn
    φ.continuous.continuousOn φ.hasCompactSupport
  have hind : Integrable ((tsupport φ).indicator (fun x => f x * φ x)) volume :=
    (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hlocal
  have heq : (tsupport φ).indicator (fun x => f x * φ x) =
      (fun x => f x * φ x) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  rwa [heq] at hind

/-- Distributional derivative-zero implies a.e. constancy on the actual
connected open half-line, with no pointwise regularity hypothesis. -/
theorem ae_eq_const_of_testDerivative_integral_eq_zero {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi (0:ℝ)) volume)
    (hzero : ∀ φ : HalfLineTest, ∫ x : ℝ, f x * testDerivative φ x = 0) :
    ∃ c : ℂ, f =ᵐ[halfLineMeasure] (fun _ => c) := by
  let c : ℂ := ∫ x : ℝ, f x * boundaryTest x
  have hboundary : Integrable (fun x : ℝ => boundaryTest x) volume :=
    boundaryTest.continuous.integrable_of_hasCompactSupport boundaryTest.hasCompactSupport
  have hpair (φ : HalfLineTest) :
      (∫ x : ℝ, f x * φ x) = (∫ x : ℝ, φ x) * c := by
    let m : ℂ := ∫ x : ℝ, φ x
    let q : HalfLineTest := φ - m • boundaryTest
    have hφ : Integrable (fun x : ℝ => φ x) volume :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have hmean : ∫ x : ℝ, q x = 0 := by
      change (∫ x : ℝ, φ x - m * boundaryTest x) = 0
      rw [integral_sub hφ (hboundary.const_mul m), integral_const_mul,
        boundaryTest_integral]
      simp [m]
    obtain ⟨ψ, hψ⟩ := exists_testPrimitive_of_integral_zero q hmean
    have hq : (∫ x : ℝ, f x * q x) = 0 := by
      simpa only [hψ] using hzero ψ
    have hpoint (x : ℝ) : f x * q x =
        f x * φ x - m * (f x * boundaryTest x) := by
      change f x * (φ x - m * boundaryTest x) = _
      ring
    rw [integral_congr_ae (Eventually.of_forall hpoint),
      integral_sub (locallyIntegrable_mul_test_integrable hf φ)
        ((locallyIntegrable_mul_test_integrable hf boundaryTest).const_mul m),
      integral_const_mul] at hq
    exact sub_eq_zero.mp hq
  have hann (φ : HalfLineTest) : ∫ x : ℝ, (f x - c) * φ x = 0 := by
    have hφ : Integrable (fun x : ℝ => φ x) volume :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    simp_rw [sub_mul]
    rw [integral_sub (locallyIntegrable_mul_test_integrable hf φ) (hφ.const_mul c),
      integral_const_mul, hpair]
    ring
  have hc : LocallyIntegrableOn (fun _ : ℝ => c) (Ioi (0:ℝ)) volume :=
    (continuous_const : Continuous (fun _ : ℝ => c)).locallyIntegrable.locallyIntegrableOn _
  have hz : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioi (0:ℝ) → f x - c = 0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi (hf.sub hc)
    intro g hg hgcomp hgsupp
    let gr : TestFunction halfLineOpen ℝ ⊤ := ⟨g, hg, hgcomp, hgsupp⟩
    let gc : HalfLineTest := TestFunction.postcompCLM Complex.ofRealCLM gr
    have h := hann gc
    change (∫ x : ℝ, (f x - c) * (g x : ℂ)) = 0 at h
    simpa only [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal,
      Pi.sub_apply, mul_comm] using h
  refine ⟨c, ?_⟩
  have hz' : ∀ᵐ x ∂halfLineMeasure, f x - c = 0 :=
    (ae_restrict_iff' measurableSet_Ioi).mpr hz
  exact hz'.mono fun _ h => sub_eq_zero.mp h

end ACInstability.Continuum
