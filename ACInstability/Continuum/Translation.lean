module

public import ACInstability.Continuum.Green
public import ACInstability.Continuum.WeakSobolev
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Actual right translation on the spatial half-line. The underlying map
is t↦x+t, and its pushforward is exactly Lebesgue measure on (x,∞).
The resulting L² map is a contraction. Translated compact tests identify
the translated weak derivative, without imposing a zero boundary value. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology LinearPMap Distributions ContDiff

namespace ACInstability.Continuum

def tailMeasure (x : ℝ) : Measure ℝ := volume.restrict (Ioi x)

theorem add_halfLine_measurePreserving (x : ℝ) :
    MeasurePreserving (fun t : ℝ => x+t) halfLineMeasure (tailMeasure x) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) x).restrict_preimage
    (s := Ioi x) measurableSet_Ioi
  have heq : (fun t : ℝ => x+t) ⁻¹' Ioi x=Ioi 0 := by
    ext t
    simp only [mem_preimage,mem_Ioi]
    constructor <;> intro ht <;> linarith
  simpa only [heq,halfLineMeasure,tailMeasure] using h

theorem tailMeasure_le_halfLine (x : ℝ≥0) : tailMeasure x≤halfLineMeasure :=
  Measure.restrict_mono (fun _ ht => x.coe_nonneg.trans_lt ht) le_rfl

theorem add_halfLine_quasiMeasurePreserving (x : ℝ≥0) :
    QuasiMeasurePreserving (fun t : ℝ => (x:ℝ)+t) halfLineMeasure halfLineMeasure :=
  (add_halfLine_measurePreserving x).quasiMeasurePreserving.mono_right
    (Measure.absolutelyContinuous_of_le (tailMeasure_le_halfLine x))

theorem rightShift_memLp (x : ℝ≥0) (u : HalfLineL2) :
    MemLp (fun t : ℝ => u ((x:ℝ)+t)) 2 halfLineMeasure :=
  ((Lp.memLp u).mono_measure (tailMeasure_le_halfLine x)).comp_measurePreserving
    (add_halfLine_measurePreserving x)

def rightShiftLinear (x : ℝ≥0) : HalfLineL2→ₗ[ℂ]HalfLineL2 where
  toFun u := (rightShift_memLp x u).toLp (fun t : ℝ => u ((x:ℝ)+t))
  map_add' u v := by
    apply Lp.ext
    have hsum := (add_halfLine_quasiMeasurePreserving x).ae_eq_comp (Lp.coeFn_add u v)
    filter_upwards [(rightShift_memLp x (u+v)).coeFn_toLp,
      (rightShift_memLp x u).coeFn_toLp,(rightShift_memLp x v).coeFn_toLp,
      Lp.coeFn_add ((rightShift_memLp x u).toLp _) ((rightShift_memLp x v).toLp _),hsum]
      with t huv hu hv hlinear hpoint
    rw [huv,hlinear]
    change (u+v) ((x:ℝ)+t)=
      ((rightShift_memLp x u).toLp _ : HalfLineL2) t+((rightShift_memLp x v).toLp _ : HalfLineL2) t
    rw [hu,hv]
    exact hpoint
  map_smul' c u := by
    change (rightShift_memLp x (c • u)).toLp (fun t : ℝ => (c • u) ((x:ℝ)+t)) =
      c • (rightShift_memLp x u).toLp (fun t : ℝ => u ((x:ℝ)+t))
    apply Lp.ext
    have hsmul := (add_halfLine_quasiMeasurePreserving x).ae_eq_comp (Lp.coeFn_smul c u)
    filter_upwards [(rightShift_memLp x (c • u)).coeFn_toLp,
      (rightShift_memLp x u).coeFn_toLp,Lp.coeFn_smul c ((rightShift_memLp x u).toLp _),hsmul]
      with t hcu hu hlinear hpoint
    rw [hcu,hlinear]
    change (c • u) ((x:ℝ)+t)=c • ((rightShift_memLp x u).toLp _ : HalfLineL2) t
    rw [hu]
    exact hpoint

theorem coeFn_rightShiftLinear (x : ℝ≥0) (u : HalfLineL2) :
    rightShiftLinear x u=ᵐ[halfLineMeasure] (fun t : ℝ => u ((x:ℝ)+t)) :=
  (rightShift_memLp x u).coeFn_toLp

theorem norm_rightShiftLinear_le (x : ℝ≥0) (u : HalfLineL2) :
    ‖rightShiftLinear x u‖≤‖u‖ := by
  change ‖(rightShift_memLp x u).toLp (fun t : ℝ => u ((x:ℝ)+t))‖≤‖u‖
  rw [Lp.norm_toLp,Lp.norm_def]
  have hm := (Lp.memLp u).mono_measure (tailMeasure_le_halfLine x)
  have heq := eLpNorm_comp_measurePreserving (p := (2:ℝ≥0∞)) hm.aestronglyMeasurable
    (add_halfLine_measurePreserving x)
  change eLpNorm (fun t : ℝ => u ((x:ℝ)+t)) 2 halfLineMeasure=
    eLpNorm (u:ℝ→ℂ) 2 (tailMeasure x) at heq
  rw [heq]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure u (tailMeasure_le_halfLine x))

/-- Right translation as the actual complex-linear L² contraction. -/
def rightShiftL2 (x : ℝ≥0) : HalfLineL2→L[ℂ]HalfLineL2 :=
  (rightShiftLinear x).mkContinuous 1 (fun u => by
    simpa only [one_mul] using norm_rightShiftLinear_le x u)

theorem coeFn_rightShiftL2 (x : ℝ≥0) (u : HalfLineL2) :
    rightShiftL2 x u=ᵐ[halfLineMeasure] (fun t : ℝ => u ((x:ℝ)+t)) :=
  coeFn_rightShiftLinear x u

theorem norm_rightShiftL2_le (x : ℝ≥0) (u : HalfLineL2) :
    ‖rightShiftL2 x u‖≤‖u‖ := norm_rightShiftLinear_le x u

theorem rightShiftL2_opNorm_le (x : ℝ≥0) : ‖rightShiftL2 x‖≤1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [one_mul] using norm_rightShiftL2_le x u

def translateTestRight (x : ℝ≥0) (φ : HalfLineTest) : HalfLineTest where
  toFun t := φ (t-(x:ℝ))
  contDiff' := φ.contDiff.comp (contDiff_id.sub contDiff_const)
  hasCompactSupport' := by
    have h := φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-(x:ℝ)))
    change HasCompactSupport (fun t : ℝ => φ (t-(x:ℝ))) at h
    exact h
  tsupport_subset' := by
    intro t ht
    have hpre := tsupport_comp_subset_preimage (φ : ℝ→ℂ)
      (continuous_id.sub continuous_const) ht
    have hpos := φ.tsupport_subset hpre
    change 0<t-(x:ℝ) at hpos
    change 0<t
    linarith [x.coe_nonneg]

@[simp] theorem translateTestRight_apply (x : ℝ≥0) (φ : HalfLineTest) (t : ℝ) :
    translateTestRight x φ t=φ (t-(x:ℝ)) := rfl

theorem translateTestRight_derivative (x : ℝ≥0) (φ : HalfLineTest) :
    testDerivative (translateTestRight x φ)=translateTestRight x (testDerivative φ) := by
  apply TestFunction.ext
  intro t
  rw [testDerivative_apply,translateTestRight_apply,testDerivative_apply]
  have h := ((φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).scomp t
    ((hasDerivAt_id t).sub_const (x:ℝ))
  have hd : HasDerivAt (fun s : ℝ => φ (s-(x:ℝ))) (deriv φ (t-(x:ℝ))) t := by
    simpa only [Function.comp_def,one_smul,id_eq] using h
  exact hd.deriv

theorem inner_rightShift_test (x : ℝ≥0) (u : HalfLineL2) (φ : HalfLineTest) :
    ⟪rightShiftL2 x u,testToL2 φ⟫_ℂ=⟪u,testToL2 (translateTestRight x φ)⟫_ℂ := by
  rw [inner_testToL2_right,inner_testToL2_right]
  calc
    _ = ∫ t : ℝ in Ioi 0, starRingEnd ℂ (rightShiftL2 x u t)*φ t := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [φ.zero_on_compl ht]
      simp
    _ = ∫ t : ℝ in Ioi 0, starRingEnd ℂ (u ((x:ℝ)+t))*φ t := by
      apply integral_congr_ae
      filter_upwards [coeFn_rightShiftL2 x u] with t ht
      rw [ht]
    _ = ∫ t : ℝ, starRingEnd ℂ (u ((x:ℝ)+t))*φ t := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [φ.zero_on_compl ht]
      simp
    _ = _ := by
      have h := (measurePreserving_add_left (volume : Measure ℝ) (x:ℝ)).integral_comp
        (MeasurableEquiv.addLeft (x:ℝ)).measurableEmbedding
        (fun s : ℝ => starRingEnd ℂ (u s)*translateTestRight x φ s)
      simpa only [translateTestRight_apply,add_sub_cancel_left] using h

theorem HasWeakDerivative.rightShift {u g : HalfLineL2} (h : HasWeakDerivative u g) (x : ℝ≥0) :
    HasWeakDerivative (rightShiftL2 x u) (rightShiftL2 x g) := by
  intro φ
  rw [inner_rightShift_test,←translateTestRight_derivative,h (translateTestRight x φ),
    ←inner_rightShift_test]

theorem rightShiftL2_zero (u : HalfLineL2) : rightShiftL2 0 u=u := by
  apply Lp.ext
  filter_upwards [coeFn_rightShiftL2 0 u] with t ht
  simpa only [NNReal.coe_zero,zero_add] using ht

theorem rightShiftL2_add (x y : ℝ≥0) (u : HalfLineL2) :
    rightShiftL2 x (rightShiftL2 y u)=rightShiftL2 (x+y) u := by
  apply Lp.ext
  have hinner := (add_halfLine_quasiMeasurePreserving x).ae_eq_comp (coeFn_rightShiftL2 y u)
  filter_upwards [coeFn_rightShiftL2 x (rightShiftL2 y u),coeFn_rightShiftL2 (x+y) u,hinner]
    with t hout htotal hin
  change rightShiftL2 y u ((x:ℝ)+t)=u ((y:ℝ)+((x:ℝ)+t)) at hin
  rw [hout,htotal,hin]
  congr 1
  push_cast
  ring

theorem rightShiftL2_mem_H1 (x : ℝ≥0) (u : sobolevH1) :
    rightShiftL2 x (u:HalfLineL2)∈sobolevH1 :=
  (mem_sobolevH1_iff _).mpr ⟨rightShiftL2 x (maximalDerivative u),
    (maximalDerivative_hasWeakDerivative u).rightShift x⟩

def rightShiftH1 (x : ℝ≥0) : sobolevH1→ₗ[ℂ]sobolevH1 where
  toFun u := ⟨rightShiftL2 x u,rightShiftL2_mem_H1 x u⟩
  map_add' u v := Subtype.ext ((rightShiftL2 x).map_add u v)
  map_smul' c u := Subtype.ext ((rightShiftL2 x).map_smul c u)

@[simp] theorem rightShiftH1_coe (x : ℝ≥0) (u : sobolevH1) :
    (rightShiftH1 x u:HalfLineL2)=rightShiftL2 x (u:HalfLineL2) := rfl

theorem maximalDerivative_rightShift (x : ℝ≥0) (u : sobolevH1) :
    maximalDerivative (rightShiftH1 x u)=rightShiftL2 x (maximalDerivative u) :=
  (maximalDerivative_hasWeakDerivative (rightShiftH1 x u)).unique
    ((maximalDerivative_hasWeakDerivative u).rightShift x)

theorem rightShiftL2_mem_H2 (x : ℝ≥0) (u : sobolevH2) :
    rightShiftL2 x (u:HalfLineL2)∈sobolevH2 :=
  (mem_sobolevH2_iff _).mpr
    ⟨rightShiftL2 x (h2FirstDerivative u:HalfLineL2),rightShiftL2 x (h2SecondDerivative u),
      (h2_hasWeakDerivative u).rightShift x,(h2_first_hasWeakDerivative u).rightShift x⟩

def rightShiftH2 (x : ℝ≥0) : sobolevH2→ₗ[ℂ]sobolevH2 where
  toFun u := ⟨rightShiftL2 x u,rightShiftL2_mem_H2 x u⟩
  map_add' u v := Subtype.ext ((rightShiftL2 x).map_add u v)
  map_smul' c u := Subtype.ext ((rightShiftL2 x).map_smul c u)

@[simp] theorem rightShiftH2_coe (x : ℝ≥0) (u : sobolevH2) :
    (rightShiftH2 x u:HalfLineL2)=rightShiftL2 x (u:HalfLineL2) := rfl

theorem h2ToH1_rightShift (x : ℝ≥0) (u : sobolevH2) :
    h2ToH1 (rightShiftH2 x u)=rightShiftH1 x (h2ToH1 u) := rfl

theorem h2FirstDerivative_rightShift (x : ℝ≥0) (u : sobolevH2) :
    h2FirstDerivative (rightShiftH2 x u)=rightShiftH1 x (h2FirstDerivative u) := by
  apply Subtype.ext
  change maximalDerivative (h2ToH1 (rightShiftH2 x u))=rightShiftL2 x (maximalDerivative (h2ToH1 u))
  rw [h2ToH1_rightShift,maximalDerivative_rightShift]

theorem h2SecondDerivative_rightShift (x : ℝ≥0) (u : sobolevH2) :
    h2SecondDerivative (rightShiftH2 x u)=rightShiftL2 x (h2SecondDerivative u) := by
  change maximalDerivative (h2FirstDerivative (rightShiftH2 x u))=rightShiftL2 x (maximalDerivative (h2FirstDerivative u))
  rw [h2FirstDerivative_rightShift,maximalDerivative_rightShift]

/-- Evaluation at x is the actual endpoint trace of the translated H¹
vector. Compatibility with the canonical continuous representative is
proved in the representative branch. -/
def traceAt (x : ℝ≥0) : sobolevH1→ₗ[ℂ]ℂ := traceLinear.comp (rightShiftH1 x)

theorem traceAt_zero (u : sobolevH1) : traceAt 0 u=trace u := by
  have heq : rightShiftH1 0 u=u := Subtype.ext (rightShiftL2_zero u)
  change trace (rightShiftH1 0 u)=trace u
  rw [heq]

theorem norm_traceAt_le (x : ℝ≥0) (u : sobolevH1) :
    ‖traceAt x u‖≤‖boundaryLift‖*(‖(u:HalfLineL2)‖+‖maximalDerivative u‖) := by
  change ‖trace (rightShiftH1 x u)‖≤_
  exact (norm_trace_le (rightShiftH1 x u)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (norm_rightShiftL2_le x u)
      (by rw [maximalDerivative_rightShift]; exact norm_rightShiftL2_le x (maximalDerivative u)))
      (norm_nonneg boundaryLift))

def traceH2At (x : ℝ≥0) : sobolevH2→ₗ[ℂ]ℂ := (traceAt x).comp h2ToH1

def derivativeTraceAt (x : ℝ≥0) : sobolevH2→ₗ[ℂ]ℂ := (traceAt x).comp h2FirstDerivative

theorem norm_traceH2At_le (x : ℝ≥0) (u : sobolevH2) :
    ‖traceH2At x u‖≤‖boundaryLift‖*(‖(u:HalfLineL2)‖+‖(h2FirstDerivative u:HalfLineL2)‖) :=
  norm_traceAt_le x (h2ToH1 u)

theorem norm_derivativeTraceAt_le (x : ℝ≥0) (u : sobolevH2) :
    ‖derivativeTraceAt x u‖≤‖boundaryLift‖*(‖(h2FirstDerivative u:HalfLineL2)‖+‖h2SecondDerivative u‖) :=
  norm_traceAt_le x (h2FirstDerivative u)

end ACInstability.Continuum
