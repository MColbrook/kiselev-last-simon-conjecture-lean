/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Linear integral equations with genuinely measurable bounded coefficients.

The local existence argument uses Mathlib's contraction theorem on the actual
Banach space of continuous curves. Coefficients need not be continuous in time.
Mathlib's interval-integral dominated-convergence and a.e. FTC theorems supply
continuity and the genuine a.e. differential equation. This foundation is for
the recalled continuum lemmas beyond the paper's unit-cell construction.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology

namespace ACInstability.IntegralODE

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Constant extension at both ends of a continuous curve on a closed interval. -/
def extendCurve {a b : ℝ} (hab : a≤b) (f : C(Icc a b,H)) (t : ℝ) : H :=
  f (projIcc a b hab t)

theorem continuous_extendCurve {a b : ℝ} (hab : a≤b) (f : C(Icc a b,H)) :
    Continuous (extendCurve hab f) :=
  f.continuous.comp continuous_projIcc

theorem extendCurve_of_mem {a b t : ℝ} (hab : a≤b) (f : C(Icc a b,H))
    (ht : t∈Icc a b) : extendCurve hab f t=f ⟨t,ht⟩ := by
  simp only [extendCurve,projIcc_of_mem hab ht]

theorem norm_extendCurve_le {a b : ℝ} (hab : a≤b) (f : C(Icc a b,H)) (t : ℝ) :
    ‖extendCurve hab f t‖≤‖f‖ := f.norm_coe_le_norm _

theorem coefficient_curve_integrableOn
    {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ‖A t‖≤M)
    (f : C(Icc a b,H)) :
    IntegrableOn (fun t => A t (extendCurve hab f t)) (Icc a b) volume := by
  have hf : AEStronglyMeasurable (extendCurve hab f) (volume.restrict (Icc a b)) :=
    (continuous_extendCurve hab f).aestronglyMeasurable.restrict
  have hm := (isBoundedBilinearMap_apply (𝕜:=ℝ) (E:=H) (F:=H)).continuous.comp_aestronglyMeasurable
    (hA.prodMk hf)
  apply (integrableOn_const (C:=M*‖f‖)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) :
    IntegrableOn (fun _ : ℝ => M*‖f‖) (Icc a b) volume).mono' hm
  filter_upwards [hAM] with t ht
  exact ((A t).le_opNorm (extendCurve hab f t)).trans
    (mul_le_mul ht (norm_extendCurve_le hab f t) (norm_nonneg _) hM)

/-- The actual Volterra map on the complete space of continuous curves. -/
def picard {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ‖A t‖≤M)
    (u₀ : H) (f : C(Icc a b,H)) : C(Icc a b,H) where
  toFun t := u₀+∫ s in a..t.1, A s (extendCurve hab f s)
  continuous_toFun := by
    have hi := coefficient_curve_integrableOn hab hM A hA hAM f
    have hc : ContinuousOn (fun t : ℝ => ∫ s in a..t, A s (extendCurve hab f s))
        (Icc a b) := by
      have hh := intervalIntegral.continuousOn_primitive_interval (a:=a) (b:=b)
        (by simpa only [uIcc_of_le hab] using hi)
      simpa only [uIcc_of_le hab] using hh
    exact continuous_const.add (hc.comp_continuous continuous_subtype_val (fun t => t.property))

@[simp] theorem picard_apply {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ‖A t‖≤M)
    (u₀ : H) (f : C(Icc a b,H)) (t : Icc a b) :
    picard hab hM A hA hAM u₀ f t=u₀+∫ s in a..t.1, A s (extendCurve hab f s) := rfl

theorem picard_norm_sub_le {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ‖A t‖≤M)
    (u₀ : H) (f g : C(Icc a b,H)) :
    ‖picard hab hM A hA hAM u₀ f-picard hab hM A hA hAM u₀ g‖≤
      (M*(b-a))*‖f-g‖ := by
  have hlen : 0≤b-a := sub_nonneg.mpr hab
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hfi : IntervalIntegrable (fun s => A s (extendCurve hab f s)) volume a t.1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((coefficient_curve_integrableOn hab hM A hA hAM f).mono_set
        (Icc_subset_Icc le_rfl t.2.2))
  have hgi : IntervalIntegrable (fun s => A s (extendCurve hab g s)) volume a t.1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((coefficient_curve_integrableOn hab hM A hA hAM g).mono_set
        (Icc_subset_Icc le_rfl t.2.2))
  change ‖picard hab hM A hA hAM u₀ f t-picard hab hM A hA hAM u₀ g t‖≤_
  rw [picard_apply,picard_apply,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub hfi hgi]
  have hwhole : ∀ᵐ s : ℝ, s∈Icc a b → ‖A s‖≤M :=
    (ae_restrict_iff' measurableSet_Icc).mp hAM
  have hi : ‖∫ s in a..t.1,
      (A s (extendCurve hab f s)-A s (extendCurve hab g s))‖≤
      (M*‖f-g‖)*|t.1-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [hwhole] with s hs hst
    rw [uIoc_of_le t.2.1] at hst
    have hAs := hs ⟨hst.1.le,hst.2.trans t.2.2⟩
    rw [← map_sub]
    change ‖A s (extendCurve hab (f-g) s)‖≤_
    exact ((A s).le_opNorm _).trans
      (mul_le_mul hAs (norm_extendCurve_le hab (f-g) s) (norm_nonneg _) hM)
  rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 a)
    (mul_nonneg hM (norm_nonneg _))).trans_eq (by ring))

theorem picard_contracting {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ‖A t‖≤M)
    (hsmall : M*(b-a)<1) (u₀ : H) :
    ContractingWith (Real.toNNReal (M*(b-a))) (picard hab hM A hA hAM u₀) := by
  have hq : 0≤M*(b-a) := mul_nonneg hM (sub_nonneg.mpr hab)
  constructor
  · exact_mod_cast (show (Real.toNNReal (M*(b-a)):ℝ)<1 by
      simpa only [Real.coe_toNNReal _ hq] using hsmall)
  · apply LipschitzWith.of_dist_le_mul
    intro f g
    simpa only [dist_eq_norm,Real.coe_toNNReal _ hq] using
      picard_norm_sub_le hab hM A hA hAM u₀ f g

/-- Existence and uniqueness of the actual local integral equation, with
merely a.e. strongly measurable coefficients and an a.e. norm bound. -/
theorem existsUnique_local_integral_solution {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ‖A t‖≤M)
    (hsmall : M*(b-a)<1) (u₀ : H) :
    ∃! f : C(Icc a b,H), ∀ t : Icc a b,
      f t=u₀+∫ s in a..t.1, A s (extendCurve hab f s) := by
  let P := picard hab hM A hA hAM u₀
  have hP : ContractingWith (Real.toNNReal (M*(b-a))) P :=
    picard_contracting hab hM A hA hAM hsmall u₀
  refine ⟨ContractingWith.fixedPoint P hP,?_,?_⟩
  · intro t
    exact (congrArg (fun f : C(Icc a b,H) => f t) hP.fixedPoint_isFixedPt).symm
  · intro f hf
    apply hP.fixedPoint_unique
    change P f=f
    ext t
    exact (hf t).symm

/-- The unique genuine short-interval solution, selected by Mathlib's
contraction theorem. Every later use is accompanied by its integral identity. -/
def localSolution {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ‖A t‖≤M)
    (hsmall : M*(b-a)<1) (u₀ : H) : C(Icc a b,H) :=
  ContractingWith.fixedPoint (picard hab hM A hA hAM u₀)
    (picard_contracting hab hM A hA hAM hsmall u₀)

theorem localSolution_spec {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ‖A t‖≤M)
    (hsmall : M*(b-a)<1) (u₀ : H) (t : Icc a b) :
    localSolution hab hM A hA hAM hsmall u₀ t=
      u₀+∫ s in a..t.1, A s (extendCurve hab (localSolution hab hM A hA hAM hsmall u₀) s) := by
  exact (congrArg (fun f : C(Icc a b,H) => f t)
    (picard_contracting hab hM A hA hAM hsmall u₀).fixedPoint_isFixedPt).symm

theorem localSolution_integral_eq {a b M t : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M)
    (hsmall : M*(b-a)<1) (u₀ : H) (ht : t∈Icc a b) :
    extendCurve hab (localSolution hab hM A hA hAM hsmall u₀) t=
      u₀+∫ s in a..t, A s (extendCurve hab (localSolution hab hM A hA hAM hsmall u₀) s) := by
  rw [extendCurve_of_mem hab _ ht]
  exact localSolution_spec hab hM A hA hAM hsmall u₀ ⟨t,ht⟩

theorem localSolution_initial {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ‖A t‖≤M)
    (hsmall : M*(b-a)<1) (u₀ : H) :
    localSolution hab hM A hA hAM hsmall u₀ ⟨a,le_rfl,hab⟩=u₀ := by
  simpa only [intervalIntegral.integral_same,add_zero] using
    localSolution_spec hab hM A hA hAM hsmall u₀ ⟨a,le_rfl,hab⟩

theorem localSolution_norm_le {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ‖A t‖≤M)
    (hsmall : M*(b-a)<1) (u₀ : H) :
    ‖localSolution hab hM A hA hAM hsmall u₀‖≤‖u₀‖/(1-M*(b-a)) := by
  have hq : 0≤M*(b-a) := mul_nonneg hM (sub_nonneg.mpr hab)
  have hzero : ‖picard hab hM A hA hAM u₀ (0:C(Icc a b,H))‖≤‖u₀‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    simp [picard,extendCurve]
  have hd := (picard_contracting hab hM A hA hAM hsmall u₀).dist_fixedPoint_le
    (0:C(Icc a b,H))
  have hh : ‖localSolution hab hM A hA hAM hsmall u₀‖≤
      ‖picard hab hM A hA hAM u₀ (0:C(Icc a b,H))‖/(1-M*(b-a)) := by
    simpa only [dist_eq_norm,zero_sub,norm_neg,localSolution,Real.coe_toNNReal _ hq] using hd
  exact hh.trans (div_le_div_of_nonneg_right hzero (sub_pos.mpr hsmall).le)

/-- The constructed curve solves the actual measurable-coefficient ODE a.e.
in the interval. This is obtained from the Bochner integral a.e. FTC. -/
theorem localSolution_hasDerivAt_ae {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ‖A t‖≤M)
    (hsmall : M*(b-a)<1) (u₀ : H) :
    ∀ᵐ t : ℝ, t∈Ioo a b →
      HasDerivAt (extendCurve hab (localSolution hab hM A hA hAM hsmall u₀))
        (A t (extendCurve hab (localSolution hab hM A hA hAM hsmall u₀) t)) t := by
  let f := localSolution hab hM A hA hAM hsmall u₀
  have hi : IntervalIntegrable (fun s => A s (extendCurve hab f s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (coefficient_curve_integrableOn hab hM A hA hAM f)
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht htab
  have hd := (ht (by rw [uIcc_of_le hab]; exact ⟨htab.1.le,htab.2.le⟩)
    a (by simp only [uIcc_of_le hab,mem_Icc,le_refl,true_and]; exact hab)).const_add u₀
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds htab.1 htab.2] with s hs
  exact localSolution_integral_eq hab hM A hA hAM hsmall u₀ ⟨hs.1.le,hs.2.le⟩

end ACInstability.IntegralODE
