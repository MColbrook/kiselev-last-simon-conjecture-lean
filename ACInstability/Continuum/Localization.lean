/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.RepresentativeHolder
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Genuine L² localization of bounded continuous representatives. The
localization factors continuously through their restriction to a compact
interval; no value outside that interval affects the resulting L² vector. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap ENNReal NNReal BoundedContinuousFunction

namespace ACInstability.Continuum

theorem localizedBF_memLp (L : ℝ≥0) (F : ℝ →ᵇ ℂ) :
    MemLp ((Ioc (0:ℝ) L).indicator (F:ℝ→ℂ)) 2 halfLineMeasure := by
  have hs : Function.support ((Ioc (0:ℝ) L).indicator (F:ℝ→ℂ)) ⊆ Icc (0:ℝ) L := by
    intro x hx
    by_contra hn
    have hn' : x ∉ Ioc (0:ℝ) L := fun ht => hn ⟨ht.1.le,ht.2⟩
    exact hx (indicator_of_notMem hn' F)
  have hc : HasCompactSupport ((Ioc (0:ℝ) L).indicator (F:ℝ→ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  apply hc.memLp_of_bound (F.continuous.aestronglyMeasurable.indicator measurableSet_Ioc) ‖F‖
  filter_upwards [] with x
  by_cases hx : x ∈ Ioc (0:ℝ) L
  · simpa only [indicator_of_mem hx] using F.norm_coe_le_norm x
  · simpa only [indicator_of_notMem hx,norm_zero] using norm_nonneg F

def localizedBF (L : ℝ≥0) (F : ℝ →ᵇ ℂ) : HalfLineL2 :=
  (localizedBF_memLp L F).toLp ((Ioc (0:ℝ) L).indicator (F:ℝ→ℂ))

theorem coeFn_localizedBF (L : ℝ≥0) (F : ℝ →ᵇ ℂ) :
    (fun x => localizedBF L F x) =ᵐ[halfLineMeasure] (Ioc (0:ℝ) L).indicator (F:ℝ→ℂ) :=
  (localizedBF_memLp L F).coeFn_toLp

def localizeBFLinear (L : ℝ≥0) : (ℝ →ᵇ ℂ) →ₗ[ℂ] HalfLineL2 where
  toFun := localizedBF L
  map_add' F G := by
    apply Lp.ext
    filter_upwards [coeFn_localizedBF L (F+G),coeFn_localizedBF L F,
      coeFn_localizedBF L G,Lp.coeFn_add (localizedBF L F) (localizedBF L G)]
      with x hs hF hG ha
    rw [hs,ha,Pi.add_apply,hF,hG]
    by_cases hx : x ∈ Ioc (0:ℝ) L <;> simp [hx]
  map_smul' c F := by
    change localizedBF L (c • F)=c • localizedBF L F
    apply Lp.ext
    filter_upwards [coeFn_localizedBF L (c • F),coeFn_localizedBF L F,
      Lp.coeFn_smul c (localizedBF L F)] with x hs hF hc
    rw [hs,hc,Pi.smul_apply,hF]
    by_cases hx : x ∈ Ioc (0:ℝ) L <;> simp [hx]

theorem localizedBF_norm_le (L : ℝ≥0) (F : ℝ →ᵇ ℂ) :
    ‖localizedBF L F‖ ≤ Real.sqrt (L:ℝ)*‖F‖ := by
  have hfinite := halfLineMeasure_Ioc_zero L
  let χ : HalfLineL2 := indicatorConstLp 2 measurableSet_Ioc hfinite ((‖F‖:ℝ):ℂ)
  have hbound : ‖localizedBF L F‖ ≤ ‖χ‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [coeFn_localizedBF L F,indicatorConstLp_coeFn (p:=2)
      (hs:=measurableSet_Ioc) (hμs:=hfinite) (c:=((‖F‖:ℝ):ℂ))] with x hF hχ
    change χ x=(Ioc (0:ℝ) L).indicator (fun _ => ((‖F‖:ℝ):ℂ)) x at hχ
    rw [hF,hχ]
    by_cases hx : x ∈ Ioc (0:ℝ) L
    · simpa only [indicator_of_mem hx,Complex.norm_real,norm_norm] using F.norm_coe_le_norm x
    · simp only [indicator_of_notMem hx,norm_zero,le_refl]
  have hμ : halfLineMeasure (Ioc (0:ℝ) L)=ENNReal.ofReal (L:ℝ) := by
    simpa only [NNReal.coe_zero,sub_zero] using halfLineMeasure_Ioc (0:ℝ≥0) L
  have hnorm : ‖χ‖=Real.sqrt (L:ℝ)*‖F‖ := by
    dsimp only [χ]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp only [Complex.norm_real,norm_norm,measureReal_def,hμ,
      ENNReal.toReal_ofNat,Real.sqrt_eq_rpow]
    have hr : (ENNReal.ofReal (L:ℝ)).toReal=(L:ℝ) := ENNReal.toReal_ofReal L.property
    rw [hr]
    ring
  exact hbound.trans_eq hnorm

def localizeBF (L : ℝ≥0) : (ℝ →ᵇ ℂ) →L[ℂ] HalfLineL2 :=
  (localizeBFLinear L).mkContinuous (Real.sqrt (L:ℝ)) (localizedBF_norm_le L)

def clampExtendLinear (L : ℝ≥0) : (Icc (0:ℝ) L →ᵇ ℂ) →ₗ[ℂ] (ℝ →ᵇ ℂ) where
  toFun F := F.compContinuous ⟨projIcc (0:ℝ) L L.property,continuous_projIcc⟩
  map_add' F G := by ext x; rfl
  map_smul' c F := by ext x; rfl

theorem clampExtendLinear_norm_le (L : ℝ≥0) (F : Icc (0:ℝ) L →ᵇ ℂ) :
    ‖clampExtendLinear L F‖ ≤ ‖F‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr
  intro x
  exact F.norm_coe_le_norm (projIcc (0:ℝ) L L.property x)

def clampExtend (L : ℝ≥0) : (Icc (0:ℝ) L →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ) :=
  (clampExtendLinear L).mkContinuous 1 (fun F => by
    simpa only [one_mul] using clampExtendLinear_norm_le L F)

theorem clampExtend_apply (L : ℝ≥0) (F : Icc (0:ℝ) L →ᵇ ℂ) (x : ℝ) :
    clampExtend L F x=F (projIcc (0:ℝ) L L.property x) := rfl

theorem localizedBF_clamp_restrict (L : ℝ≥0) (F : ℝ →ᵇ ℂ) :
    localizedBF L F=localizedBF L (clampExtend L (F.domRestrict (Icc (0:ℝ) L))) := by
  apply Lp.ext
  filter_upwards [coeFn_localizedBF L F,
    coeFn_localizedBF L (clampExtend L (F.domRestrict (Icc (0:ℝ) L)))] with x hF hG
  rw [hF,hG]
  by_cases hx : x ∈ Ioc (0:ℝ) L
  · simp only [indicator_of_mem hx,clampExtend_apply,BoundedContinuousFunction.domRestrict_apply]
    have hp : projIcc (0:ℝ) L L.property x=(⟨x,⟨hx.1.le,hx.2⟩⟩ : Icc (0:ℝ) L) :=
      projIcc_of_mem L.property ⟨hx.1.le,hx.2⟩
    exact (congrArg (fun y : Icc (0:ℝ) L => F (y:ℝ)) hp).symm
  · simp only [indicator_of_notMem hx]

end ACInstability.Continuum
