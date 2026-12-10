/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.WholeLineWeak
public import ACInstability.Continuum.Translation

/-! True translated restriction and reflection of whole-line L² vectors,
including transport of actual weak derivatives. Growing first-order weak
solutions vanish by applying the proved half-line exponential theorem on
every translated tail. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace Topology LinearPMap Distributions ContDiff
namespace ACInstability.Floquet.WholeLine

theorem rightRestrict_qmp (a : ℝ) :
    QuasiMeasurePreserving (fun t : ℝ => a+t) Continuum.halfLineMeasure volume :=
  (Continuum.add_halfLine_measurePreserving a).quasiMeasurePreserving.mono_right
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem rightRestrict_memLp (a : ℝ) (u : WholeLineL2) :
    MemLp (fun t : ℝ => u (a+t)) 2 Continuum.halfLineMeasure :=
  ((Lp.memLp u).mono_measure Measure.restrict_le_self).comp_measurePreserving
    (Continuum.add_halfLine_measurePreserving a)

def rightRestrictLinear (a : ℝ) : WholeLineL2→ₗ[ℂ]Continuum.HalfLineL2 where
  toFun u := (rightRestrict_memLp a u).toLp (fun t : ℝ => u (a+t))
  map_add' u v := by
    apply Lp.ext
    have hsum := (rightRestrict_qmp a).ae_eq_comp (Lp.coeFn_add u v)
    filter_upwards [(rightRestrict_memLp a (u+v)).coeFn_toLp,
      (rightRestrict_memLp a u).coeFn_toLp,(rightRestrict_memLp a v).coeFn_toLp,
      Lp.coeFn_add ((rightRestrict_memLp a u).toLp _) ((rightRestrict_memLp a v).toLp _),hsum]
      with t huv hu hv hlinear hpoint
    rw [huv,hlinear]
    change (u+v) (a+t)=
      ((rightRestrict_memLp a u).toLp _ : Continuum.HalfLineL2) t+
        ((rightRestrict_memLp a v).toLp _ : Continuum.HalfLineL2) t
    rw [hu,hv]
    exact hpoint
  map_smul' c u := by
    change (rightRestrict_memLp a (c • u)).toLp (fun t : ℝ => (c • u) (a+t))=
      c • (rightRestrict_memLp a u).toLp (fun t : ℝ => u (a+t))
    apply Lp.ext
    have hsmul := (rightRestrict_qmp a).ae_eq_comp (Lp.coeFn_smul c u)
    filter_upwards [(rightRestrict_memLp a (c • u)).coeFn_toLp,
      (rightRestrict_memLp a u).coeFn_toLp,Lp.coeFn_smul c ((rightRestrict_memLp a u).toLp _),hsmul]
      with t hcu hu hlinear hpoint
    rw [hcu,hlinear]
    change (c • u) (a+t)=c • ((rightRestrict_memLp a u).toLp _ : Continuum.HalfLineL2) t
    rw [hu]
    exact hpoint

theorem coeFn_rightRestrictLinear (a : ℝ) (u : WholeLineL2) :
    rightRestrictLinear a u=ᵐ[Continuum.halfLineMeasure] (fun t : ℝ => u (a+t)) :=
  (rightRestrict_memLp a u).coeFn_toLp

theorem norm_rightRestrictLinear_le (a : ℝ) (u : WholeLineL2) :
    ‖rightRestrictLinear a u‖≤‖u‖ := by
  change ‖(rightRestrict_memLp a u).toLp (fun t : ℝ => u (a+t))‖≤‖u‖
  rw [Lp.norm_toLp,Lp.norm_def]
  have hm := (Lp.memLp u).mono_measure (Measure.restrict_le_self (s:=Ioi a))
  have heq := eLpNorm_comp_measurePreserving (p:=(2:ℝ≥0∞)) hm.aestronglyMeasurable
    (Continuum.add_halfLine_measurePreserving a)
  change eLpNorm (fun t : ℝ => u (a+t)) 2 Continuum.halfLineMeasure=
    eLpNorm (u:ℝ→ℂ) 2 (volume.restrict (Ioi a)) at heq
  rw [heq]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_mono_measure u Measure.restrict_le_self)

def rightRestrict (a : ℝ) : WholeLineL2→L[ℂ]Continuum.HalfLineL2 :=
  (rightRestrictLinear a).mkContinuous 1 (fun u => by
    simpa only [one_mul] using norm_rightRestrictLinear_le a u)

theorem coeFn_rightRestrict (a : ℝ) (u : WholeLineL2) :
    rightRestrict a u=ᵐ[Continuum.halfLineMeasure] (fun t : ℝ => u (a+t)) :=
  coeFn_rightRestrictLinear a u

def translatedTest (a : ℝ) (φ : Continuum.HalfLineTest) : WholeLineTest where
  toFun t := φ (t-a)
  contDiff' := φ.contDiff.comp (contDiff_id.sub contDiff_const)
  hasCompactSupport' := by
    exact φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-a))
  tsupport_subset' := by intro t _ht; exact mem_univ t

@[simp] theorem translatedTest_apply (a : ℝ) (φ : Continuum.HalfLineTest) (t : ℝ) :
    translatedTest a φ t=φ (t-a) := rfl

theorem translatedTest_derivative (a : ℝ) (φ : Continuum.HalfLineTest) :
    testDerivative (translatedTest a φ)=translatedTest a (Continuum.testDerivative φ) := by
  apply TestFunction.ext
  intro t
  rw [testDerivative_apply]
  change deriv (fun s : ℝ => φ (s-a)) t=Continuum.testDerivative φ (t-a)
  rw [Continuum.testDerivative_apply]
  have h := ((φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).scomp t
    ((hasDerivAt_id t).sub_const a)
  exact (by simpa only [Function.comp_def,one_smul,id_eq] using h :
    HasDerivAt (fun s : ℝ => φ (s-a)) (deriv φ (t-a)) t).deriv

theorem inner_testToL2_right (u : WholeLineL2) (φ : WholeLineTest) :
    ⟪u,testToL2 φ⟫_ℂ=∫ x : ℝ,starRingEnd ℂ (u x)*φ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_testToL2 φ] with x hx
  rw [hx]
  simp only [RCLike.inner_apply,mul_comm]

theorem inner_rightRestrict_test (a : ℝ) (u : WholeLineL2) (φ : Continuum.HalfLineTest) :
    ⟪rightRestrict a u,Continuum.testToL2 φ⟫_ℂ=⟪u,testToL2 (translatedTest a φ)⟫_ℂ := by
  rw [Continuum.inner_testToL2_right,inner_testToL2_right]
  calc
    _ = ∫ t : ℝ in Ioi 0,starRingEnd ℂ (rightRestrict a u t)*φ t := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [φ.zero_on_compl ht]
      simp
    _ = ∫ t : ℝ in Ioi 0,starRingEnd ℂ (u (a+t))*φ t := by
      apply integral_congr_ae
      filter_upwards [coeFn_rightRestrict a u] with t ht
      rw [ht]
    _ = ∫ t : ℝ,starRingEnd ℂ (u (a+t))*φ t := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [φ.zero_on_compl ht]
      simp
    _ = _ := by
      have h := (measurePreserving_add_left (volume:Measure ℝ) a).integral_comp
        (MeasurableEquiv.addLeft a).measurableEmbedding
        (fun s : ℝ => starRingEnd ℂ (u s)*translatedTest a φ s)
      simpa only [translatedTest_apply,add_sub_cancel_left] using h

theorem HasWeakDerivative.rightRestrict {u g : WholeLineL2}
    (h : HasWeakDerivative u g) (a : ℝ) :
    Continuum.HasWeakDerivative (rightRestrict a u) (rightRestrict a g) := by
  intro φ
  rw [inner_rightRestrict_test,←translatedTest_derivative,h (translatedTest a φ),
    ←inner_rightRestrict_test]

theorem whole_weakODE_growing_zero (u : WholeLineL2) (h : HasWeakDerivative u u) : u=0 := by
  have hzero (a : ℝ) : rightRestrict a u=0 :=
    Continuum.weakODE_growing_eq_zero _ (h.rightRestrict a)
  have htail (a : ℝ) : ∀ᵐ t : ℝ ∂volume.restrict (Ioi a),u t=0 := by
    have hsource : ∀ᵐ t : ℝ ∂Continuum.halfLineMeasure,u (a+t)=0 := by
      filter_upwards [coeFn_rightRestrict a u,
        Lp.coeFn_zero ℂ 2 Continuum.halfLineMeasure] with t ht h0
      rw [←ht,hzero a]
      exact h0
    have hm := ae_map_iff (p:=fun t : ℝ => u t=0)
      (Continuum.add_halfLine_measurePreserving a).aemeasurable
      (measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable measurable_const)
    rw [(Continuum.add_halfLine_measurePreserving a).map_eq] at hm
    exact hm.mpr hsource
  have hglobal (a : ℤ) : ∀ᵐ t : ℝ ∂volume,(a:ℝ)<t → u t=0 :=
    (ae_restrict_iff' measurableSet_Ioi).mp (htail a)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hglobal,Lp.coeFn_zero ℂ 2 (volume:Measure ℝ)] with x hx h0
  obtain ⟨a,ha⟩ := exists_int_lt x
  exact (hx a ha).trans h0.symm

def reflection : WholeLineL2→ₗᵢ[ℂ]WholeLineL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => -x)
    (Measure.measurePreserving_neg (volume:Measure ℝ))

theorem coeFn_reflection (u : WholeLineL2) :
    reflection u=ᵐ[volume] (fun x : ℝ => u (-x)) :=
  Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg (volume:Measure ℝ))

def reflectionTest (φ : WholeLineTest) : WholeLineTest where
  toFun x := φ (-x)
  contDiff' := φ.contDiff.comp contDiff_neg
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ)
  tsupport_subset' := by intro x _; exact mem_univ x

@[simp] theorem reflectionTest_apply (φ : WholeLineTest) (x : ℝ) :
    reflectionTest φ x=φ (-x) := rfl

theorem reflectionTest_derivative (φ : WholeLineTest) :
    testDerivative (reflectionTest φ)= -reflectionTest (testDerivative φ) := by
  apply TestFunction.ext
  intro x
  rw [testDerivative_apply]
  change deriv (fun s : ℝ => φ (-s)) x= -testDerivative φ (-x)
  rw [testDerivative_apply]
  have h := ((φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).scomp x
    (hasDerivAt_neg x)
  exact (by simpa only [Function.comp_def,neg_one_smul] using h :
    HasDerivAt (fun s : ℝ => φ (-s)) (-deriv φ (-x)) x).deriv

theorem inner_reflection_test (u : WholeLineL2) (φ : WholeLineTest) :
    ⟪reflection u,testToL2 φ⟫_ℂ=⟪u,testToL2 (reflectionTest φ)⟫_ℂ := by
  rw [inner_testToL2_right,inner_testToL2_right]
  calc
    _ = ∫ x : ℝ,starRingEnd ℂ (u (-x))*φ x := by
      apply integral_congr_ae
      filter_upwards [coeFn_reflection u] with x hx
      rw [hx]
    _ = _ := by
      have h := (Measure.measurePreserving_neg (volume:Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun s : ℝ => starRingEnd ℂ (u s)*reflectionTest φ s)
      simpa only [reflectionTest_apply,neg_neg] using h

theorem HasWeakDerivative.reflection {u g : WholeLineL2} (h : HasWeakDerivative u g) :
    HasWeakDerivative (reflection u) (-reflection g) := by
  intro φ
  have hh := h (reflectionTest φ)
  rw [reflectionTest_derivative,map_neg,inner_neg_right] at hh
  rw [inner_neg_left,neg_neg,inner_reflection_test]
  rw [inner_reflection_test g φ]
  exact neg_injective hh

theorem whole_weakODE_decaying_zero (u : WholeLineL2) (h : HasWeakDerivative u (-u)) : u=0 := by
  have hr : HasWeakDerivative (reflection u) (reflection u) := by
    simpa only [map_neg,neg_neg] using h.reflection
  have hz := whole_weakODE_growing_zero (reflection u) hr
  exact reflection.injective (hz.trans (map_zero reflection).symm)
end ACInstability.Floquet.WholeLine
