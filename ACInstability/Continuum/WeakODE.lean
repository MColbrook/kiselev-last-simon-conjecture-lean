/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.DistributionConstant
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.LinearCombination

/-!
Actual scalar weak ODEs on the half-line. Smooth integrating factors reduce
`u'=r u` to the proved distributional constant lemma. These facts identify
the endpoint quotient of the closed Sobolev derivative, without assuming
pointwise regularity of an arbitrary `L²` representative.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace ACInstability.Continuum

def testMulSmooth (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (φ : HalfLineTest) :
    HalfLineTest := by
  let F : ℝ → ℂ := fun x => f x * φ x
  have hs : Function.support F ⊆ tsupport φ := by
    intro x hx
    apply subset_tsupport φ
    intro hφ
    exact hx (by simp [F, hφ])
  exact ⟨F, hf.mul φ.contDiff,
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport hs,
    (closure_minimal hs (isClosed_tsupport φ)).trans φ.tsupport_subset⟩

theorem inner_testToL2_right (u : HalfLineL2) (φ : HalfLineTest) :
    ⟪u, testToL2 φ⟫_ℂ = ∫ x : ℝ, starRingEnd ℂ (u x) * φ x := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, starRingEnd ℂ (u x) * φ x ∂halfLineMeasure := by
      apply integral_congr_ae
      filter_upwards [coeFn_testToL2 φ] with x hx
      rw [hx]
      simp only [RCLike.inner_apply, mul_comm]
    _ = _ := by
      change (∫ x in Ioi (0:ℝ), starRingEnd ℂ (u x) * φ x) = _
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [φ.zero_on_compl hx]
      simp

def realExponential (r x : ℝ) : ℂ := (Real.exp (r*x) : ℂ)

theorem realExponential_contDiff (r : ℝ) : ContDiff ℝ ∞ (realExponential r) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

theorem realExponential_hasDerivAt (r x : ℝ) :
    HasDerivAt (realExponential r) ((r:ℂ) * realExponential r x) x := by
  change HasDerivAt (fun y : ℝ => (Real.exp (r*y):ℂ))
    ((r:ℂ) * (Real.exp (r*x):ℂ)) x
  simpa only [realExponential, Function.comp_def, id_eq, mul_one,
    Complex.ofReal_mul, mul_comm] using
    ((Real.hasDerivAt_exp (r*x)).comp x ((hasDerivAt_id x).const_mul r)).ofReal_comp

theorem realExponential_neg_mul (r x : ℝ) :
    realExponential (-r) x * realExponential r x = 1 := by
  simp only [realExponential, ← Complex.ofReal_mul, ← Real.exp_add,
    neg_mul, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]

theorem realExponential_mul_neg (r x : ℝ) :
    realExponential r x * realExponential (-r) x = 1 := by
  rw [mul_comm, realExponential_neg_mul]

/-- All `L²` weak solutions of the actual constant first-order equation
are the ordinary exponential solutions almost everywhere. -/
theorem weakODE_real_exponential (u : HalfLineL2) (r : ℝ)
    (hweak : HasWeakDerivative u ((r:ℂ) • u)) :
    ∃ c : ℂ, (fun x => u x) =ᵐ[halfLineMeasure]
      (fun x => c * realExponential r x) := by
  have hloc : LocallyIntegrableOn (fun x => u x) (Ioi (0:ℝ)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp u).locallyIntegrable (by norm_num))
  have hconj : LocallyIntegrableOn (fun x => starRingEnd ℂ (u x)) (Ioi (0:ℝ)) volume :=
    Complex.conjCLE.toContinuousLinearMap.locallyIntegrableOn_comp hloc
  let f : ℝ → ℂ := fun x => realExponential (-r) x * starRingEnd ℂ (u x)
  have hf : LocallyIntegrableOn f (Ioi (0:ℝ)) volume := by
    simpa only [f, mul_comm] using hconj.mul_continuousOn
      (realExponential_contDiff (-r)).continuous.continuousOn isOpen_Ioi.isLocallyClosed
  have hweakIntegral (ψ : HalfLineTest) :
      (∫ x : ℝ, starRingEnd ℂ (u x) * testDerivative ψ x) =
        -(r:ℂ) * (∫ x : ℝ, starRingEnd ℂ (u x) * ψ x) := by
    have h := hweak ψ
    rw [inner_testToL2_right, inner_smul_left, inner_testToL2_right] at h
    simpa only [Complex.conj_ofReal, neg_mul] using h
  have hzero (φ : HalfLineTest) : ∫ x : ℝ, f x * testDerivative φ x = 0 := by
    let ψ := testMulSmooth (realExponential (-r)) (realExponential_contDiff (-r)) φ
    have hder (x : ℝ) : testDerivative ψ x =
        realExponential (-r) x * testDerivative φ x -
          (r:ℂ) * (realExponential (-r) x * φ x) := by
      have hd := (realExponential_hasDerivAt (-r) x).mul
        ((φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
      change HasDerivAt ψ _ x at hd
      rw [testDerivative_apply, hd.deriv, testDerivative_apply]
      simp only [Complex.ofReal_neg]
      ring
    have hpoint (x : ℝ) : starRingEnd ℂ (u x) * testDerivative ψ x =
        f x * testDerivative φ x - (r:ℂ) * (f x * φ x) := by
      rw [hder]
      dsimp only [f]
      ring
    have hpoint' (x : ℝ) : starRingEnd ℂ (u x) * ψ x = f x * φ x := by
      change starRingEnd ℂ (u x) * (realExponential (-r) x * φ x) = _
      dsimp only [f]
      ring
    have h := hweakIntegral ψ
    rw [integral_congr_ae (Eventually.of_forall hpoint),
      integral_sub (locallyIntegrable_mul_test_integrable hf (testDerivative φ))
        ((locallyIntegrable_mul_test_integrable hf φ).const_mul (r:ℂ)),
      integral_const_mul, integral_congr_ae (Eventually.of_forall hpoint')] at h
    linear_combination h
  obtain ⟨c, hc⟩ := ae_eq_const_of_testDerivative_integral_eq_zero hf hzero
  refine ⟨starRingEnd ℂ c, ?_⟩
  filter_upwards [hc] with x hx
  have hcx := congrArg (starRingEnd ℂ) hx
  change starRingEnd ℂ (realExponential (-r) x * starRingEnd ℂ (u x)) =
    starRingEnd ℂ c at hcx
  simp only [map_mul, realExponential, Complex.conj_ofReal, Complex.conj_conj] at hcx
  have hinv := realExponential_mul_neg r x
  calc
    u x = (realExponential r x * realExponential (-r) x) * u x := by rw [hinv, one_mul]
    _ = realExponential r x * (realExponential (-r) x * u x) := mul_assoc _ _ _
    _ = realExponential r x * starRingEnd ℂ c := by rw [show
        realExponential (-r) x * u x = starRingEnd ℂ c from hcx]
    _ = starRingEnd ℂ c * realExponential r x := mul_comm _ _

/-- A growing exponential cannot be a nonzero half-line `L²` function. -/
theorem weakODE_growing_eq_zero (u : HalfLineL2) (hweak : HasWeakDerivative u u) : u = 0 := by
  obtain ⟨c, hc⟩ := weakODE_real_exponential u 1 (by simpa using hweak)
  have hconst : MemLp (fun _ : ℝ => c) 2 halfLineMeasure :=
    (Lp.memLp u).of_le aestronglyMeasurable_const (by
      filter_upwards [hc, ae_restrict_mem measurableSet_Ioi] with x hx hpos
      rw [hx, norm_mul]
      have he : 1 ≤ ‖realExponential 1 x‖ := by
        simp only [realExponential, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos x)]
        exact Real.one_le_exp hpos.le
      simpa using mul_le_mul_of_nonneg_left he (norm_nonneg c))
  have hz : c = 0 := by
    have h := (memLp_const_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (by norm_num : (2:ℝ≥0∞) ≠ (⊤:ℝ≥0∞))).mp hconst
    simpa only [halfLineMeasure, Measure.restrict_apply_univ, Real.volume_Ioi,
      lt_self_iff_false, or_false] using h
  apply Lp.ext
  filter_upwards [hc, Lp.coeFn_zero ℂ 2 halfLineMeasure] with x hx h0
  have hx0 : u x = 0 := by simpa only [hz, zero_mul] using hx
  exact hx0.trans h0.symm

end ACInstability.Continuum
