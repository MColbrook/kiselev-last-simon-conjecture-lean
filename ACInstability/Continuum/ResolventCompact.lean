/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.ResolventRegularity
public import ACInstability.Continuum.Localization

/-! Actual local and relative compactness of the half-line Schrödinger
resolvent. Compact spatial cutoffs factor through Arzelà–Ascoli; bounded
potentials decaying at infinity follow by operator-norm approximation. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap NNReal BoundedContinuousFunction

namespace ACInstability.Continuum.CayleyRealization
variable {boundary : LeftBoundary} {V : BoundedRealPotential}
  (C : CayleyRealization (schrodinger boundary V))

/-- The literal L² cutoff `1_(0,L] (A-z)⁻¹`. -/
def cutoffResolvent (z : ℂ) (hz : z.im ≠ 0) (L : ℝ≥0) : HalfLineL2 →L[ℂ] HalfLineL2 :=
  (localizeBF L).comp (C.resolventRepresentative z hz)

theorem cutoffResolvent_coeFn (z : ℂ) (hz : z.im ≠ 0) (L : ℝ≥0) (f : HalfLineL2) :
    (fun x => C.cutoffResolvent z hz L f x) =ᵐ[halfLineMeasure]
      (Ioc (0:ℝ) L).indicator (fun x => C.resolventOperator z hz f x) := by
  have hl := coeFn_localizedBF L (C.resolventRepresentative z hz f)
  have hr := continuousRepresentative_ae (h2ToH1 (C.resolventToH2 z hz f))
  change (fun x => C.resolventRepresentative z hz f x) =ᵐ[halfLineMeasure]
    (fun x => C.resolventOperator z hz f x) at hr
  filter_upwards [hl,hr] with x hx hrep
  change localizedBF L (C.resolventRepresentative z hz f) x=_
  rw [hx]
  by_cases hm : x ∈ Ioc (0:ℝ) L
  · rw [indicator_of_mem hm,indicator_of_mem hm]
    exact hrep
  · rw [indicator_of_notMem hm,indicator_of_notMem hm]

theorem cutoffResolvent_isCompactOperator (z : ℂ) (hz : z.im ≠ 0) (L : ℝ≥0) :
    IsCompactOperator (C.cutoffResolvent z hz L) := by
  have he : C.cutoffResolvent z hz L=
      ((localizeBF L).comp (clampExtend L)).comp (C.resolventRestricted z hz L) := by
    apply ContinuousLinearMap.ext
    intro f
    exact localizedBF_clamp_restrict L (C.resolventRepresentative z hz f)
  rw [he]
  exact (C.resolventRestricted_isCompactOperator z hz L).clm_comp
    ((localizeBF L).comp (clampExtend L))

theorem norm_perturbation_resolvent_sub_cutoff_le (W : BoundedRealPotential)
    (z : ℂ) (hz : z.im ≠ 0) (L : ℝ≥0) (ε : ℝ) (hε : 0 ≤ ε)
    (htail : ∀ x : ℝ, (L:ℝ) ≤ x → |W x| ≤ ε) :
    ‖W.operator*C.resolventOperator z hz-W.operator*C.cutoffResolvent z hz L‖ ≤
      ε*‖C.resolventOperator z hz‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε (norm_nonneg _))
  intro f
  have hae : ∀ᵐ x ∂halfLineMeasure,
      ‖((W.operator*C.resolventOperator z hz-W.operator*C.cutoffResolvent z hz L) f) x‖ ≤
        ε*‖C.resolventOperator z hz f x‖ := by
    filter_upwards [Lp.coeFn_sub (W.operator (C.resolventOperator z hz f))
        (W.operator (C.cutoffResolvent z hz L f)),
      W.coeFn_operator (C.resolventOperator z hz f),
      W.coeFn_operator (C.cutoffResolvent z hz L f),C.cutoffResolvent_coeFn z hz L f,
      ae_restrict_mem measurableSet_Ioi] with x hs hW hWc hc hpos
    change ‖(W.operator (C.resolventOperator z hz f)-W.operator (C.cutoffResolvent z hz L f)) x‖ ≤ _
    rw [hs,Pi.sub_apply,hW,hWc,hc]
    by_cases hm : x ∈ Ioc (0:ℝ) L
    · simp only [indicator_of_mem hm,sub_self,norm_zero]
      exact mul_nonneg hε (norm_nonneg _)
    · simp only [indicator_of_notMem hm,mul_zero,sub_zero,norm_mul,
        Complex.norm_real,Real.norm_eq_abs]
      have hL : (L:ℝ) ≤ x := by
        by_contra hn
        exact hm ⟨hpos,(lt_of_not_ge hn).le⟩
      exact mul_le_mul_of_nonneg_right (htail x hL) (norm_nonneg _)
  calc
    _ ≤ ε*‖C.resolventOperator z hz f‖ := Lp.norm_le_mul_norm_of_ae_le_mul hae
    _ ≤ ε*(‖C.resolventOperator z hz‖*‖f‖) :=
      mul_le_mul_of_nonneg_left ((C.resolventOperator z hz).le_opNorm f) hε
    _ = _ := by ring

theorem perturbation_cutoff_tendsto (W : BoundedRealPotential)
    (hW : Tendsto (fun x : ℝ => W x) atTop (nhds 0))
    (z : ℂ) (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => W.operator*C.cutoffResolvent z hz (n:ℝ≥0)) atTop
      (nhds (W.operator*C.resolventOperator z hz)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε := δ/(‖C.resolventOperator z hz‖+1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨a,ha⟩ := (Metric.tendsto_atTop.mp hW) ε hε
  obtain ⟨N,hN⟩ := exists_nat_ge a
  refine ⟨N,?_⟩
  intro n hn
  have htail : ∀ x : ℝ, ((n:ℝ≥0):ℝ) ≤ x → |W x| ≤ ε := by
    intro x hx
    have hn' : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
    have hax : a ≤ x := hN.trans (hn'.trans hx)
    have hh := ha x hax
    simpa only [Real.dist_eq,sub_zero] using hh.le
  have hb := C.norm_perturbation_resolvent_sub_cutoff_le W z hz (n:ℝ≥0) ε hε.le htail
  rw [dist_eq_norm,norm_sub_rev]
  apply hb.trans_lt
  have heq : ε*(‖C.resolventOperator z hz‖+1)=δ := by
    exact div_mul_cancel₀ _ (by positivity)
  nlinarith

/-- Every bounded real decaying multiplier is relatively compact with
respect to the genuine Dirichlet/Robin Schrödinger realization. -/
theorem perturbation_resolvent_isCompactOperator (W : BoundedRealPotential)
    (hW : Tendsto (fun x : ℝ => W x) atTop (nhds 0))
    (z : ℂ) (hz : z.im ≠ 0) :
    IsCompactOperator (W.operator*C.resolventOperator z hz) := by
  apply isCompactOperator_of_tendsto (C.perturbation_cutoff_tendsto W hW z hz)
  filter_upwards [] with n
  exact (C.cutoffResolvent_isCompactOperator z hz (n:ℝ≥0)).clm_comp W.operator

end ACInstability.Continuum.CayleyRealization
