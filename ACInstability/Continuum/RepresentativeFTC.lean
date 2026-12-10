/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.Representative
public import ACInstability.Continuum.IntervalFunctional

/-!
The actual fundamental theorem of calculus for the canonical Sobolev
representatives, obtained from the dense compact-test graph by continuity.
Second Sobolev vectors have the expected ordinary first derivative. A
local continuous weak derivative gives the actual classical differential
equation at every interior point of the cell.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap NNReal BoundedContinuousFunction

namespace ACInstability.Continuum

theorem zeroRepresentativeGraph_ftc (p : dirichletDerivative.graph) (x : ℝ≥0) :
    zeroRepresentativeGraph p x = intervalIntegralCLM x (p:HalfLineL2 × HalfLineL2).2 := by
  refine testGraphEmbedding_dense.induction ?_ ?_ p
  · rintro q ⟨φ,rfl⟩
    rw [zeroRepresentativeGraph_test]
    exact (intervalIntegralCLM_testDerivative x φ).symm
  · exact isClosed_eq
      ((BoundedContinuousFunction.evalCLM ℂ (x:ℝ)).continuous.comp zeroRepresentativeGraph.continuous)
      ((intervalIntegralCLM x).continuous.comp (continuous_snd.comp continuous_subtype_val))

theorem zeroRepresentative_ftc (u : sobolevH10) (x : ℝ≥0) :
    zeroRepresentative u x = intervalIntegralCLM x (dirichletDerivative u) :=
  zeroRepresentativeGraph_ftc (pmapGraphEmbedding dirichletDerivative u) x

theorem continuousRepresentative_ftc_functional (u : sobolevH1) (x : ℝ≥0) :
    continuousRepresentative u x - trace u = intervalIntegralCLM x (maximalDerivative u) := by
  let v := chosenZeroPart u
  let c := trace u
  have hu : u = (⟨v,sobolevH10_le_H1 v.2⟩ : sobolevH1) +
      c • (⟨boundaryLift,boundaryLift_mem_H1⟩ : sobolevH1) := Subtype.ext (chosenZeroPart_eq u)
  have hD : maximalDerivative u = dirichletDerivative v - c • boundaryLift := by
    rw [hu,maximalDerivative_add_H1,maximalDerivative_smul_H1,
      maximalDerivative_of_H10,maximalDerivative_boundaryLift,smul_neg,sub_eq_add_neg]
  have hφ : intervalIntegralCLM x boundaryLift = 1 - realExponential (-1) x := by
    have h := intervalIntegralCLM_neg_boundaryLift x
    rw [map_neg] at h
    linear_combination -h
  change zeroRepresentative v x + c * boundaryLiftContinuous x - c = _
  rw [boundaryLiftContinuous_pos x x.property,zeroRepresentative_ftc,hD,
    map_sub,map_smul,hφ]
  change intervalIntegralCLM x (dirichletDerivative v) + c * realExponential (-1) x - c =
    intervalIntegralCLM x (dirichletDerivative v) - c * (1-realExponential (-1) x)
  ring

theorem continuousRepresentative_ftc_zero (u : sobolevH1) (x : ℝ≥0) :
    continuousRepresentative u x - trace u =
      ∫ t in (0:ℝ)..(x:ℝ), (maximalDerivative u) t := by
  rw [← intervalIntegralCLM_apply]
  exact continuousRepresentative_ftc_functional u x

theorem halfLineL2_intervalIntegrable (u : HalfLineL2) (x : ℝ≥0) :
    IntervalIntegrable (fun t => u t) volume (0:ℝ) x := by
  have hi : IntegrableOn (fun t => u t) (Icc (0:ℝ) x) halfLineMeasure :=
    ((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc
  have hi' := hi.mono_set (Ioc_subset_Icc_self : Ioc (0:ℝ) x ⊆ Icc (0:ℝ) x)
  change Integrable (fun t => u t)
    ((volume.restrict (Ioi (0:ℝ))).restrict (Ioc (0:ℝ) x)) at hi'
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr
    (show Ioc (0:ℝ) x ⊆ Ioi 0 from fun _ h => h.1)] at hi'
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le x.property).mpr hi'

theorem continuousRepresentative_ftc (u : sobolevH1) (x y : ℝ≥0) :
    continuousRepresentative u y - continuousRepresentative u x =
      ∫ t in (x:ℝ)..(y:ℝ), (maximalDerivative u) t := by
  have hx := continuousRepresentative_ftc_zero u x
  have hy := continuousRepresentative_ftc_zero u y
  have hi := intervalIntegral.integral_interval_sub_left
    (halfLineL2_intervalIntegrable (maximalDerivative u) y)
    (halfLineL2_intervalIntegrable (maximalDerivative u) x)
  linear_combination hy - hx + hi

theorem continuousRepresentative_h2_integral (u : sobolevH2) (y : ℝ) (hy : 0 ≤ y) :
    continuousRepresentative (h2ToH1 u) y = traceH2 u +
      ∫ t in (0:ℝ)..y, continuousRepresentative (h2FirstDerivative u) t := by
  let x : ℝ≥0 := ⟨y,hy⟩
  have h := continuousRepresentative_ftc_functional (h2ToH1 u) x
  have hi := intervalIntegralCLM_apply_of_ae x (h2FirstDerivative u:HalfLineL2)
    (continuousRepresentative (h2FirstDerivative u))
    (continuousRepresentative_ae (h2FirstDerivative u)).symm
  change continuousRepresentative (h2ToH1 u) y - traceH2 u =
    intervalIntegralCLM x (h2FirstDerivative u:HalfLineL2) at h
  rw [hi] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- Actual `H²` representatives are classically differentiable on the open
half-line, with their ordinary derivative equal to the canonical weak derivative. -/
theorem continuousRepresentative_h2_hasDerivAt (u : sobolevH2) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (continuousRepresentative (h2ToH1 u))
      (continuousRepresentative (h2FirstDerivative u) x) x := by
  have h := (hasDerivAt_const x (traceH2 u)).add
    ((continuousRepresentative (h2FirstDerivative u)).continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  change HasDerivAt (fun y : ℝ => traceH2 u +
    ∫ t in (0:ℝ)..y, continuousRepresentative (h2FirstDerivative u) t) _ x at h
  have hG : HasDerivAt (fun y : ℝ => traceH2 u +
      ∫ t in (0:ℝ)..y, continuousRepresentative (h2FirstDerivative u) t)
      (continuousRepresentative (h2FirstDerivative u) x) x := by simpa only [zero_add] using h
  apply hG.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact continuousRepresentative_h2_integral u y hy.le

/-- A locally continuous weak derivative is the true ordinary derivative
at each interior cell point. This turns the actual operator equation into
the classical cell ODE used by the transfer matrices. -/
theorem continuousRepresentative_hasDerivAt_of_weak_local
    (u : sobolevH1) (a b : ℝ≥0) (x : ℝ) (hx : x ∈ Ioo (a:ℝ) b)
    (f : ℝ → ℂ) (hf : Continuous f)
    (hweak : (fun t => (maximalDerivative u) t) =ᵐ[volume.restrict (Ioo (a:ℝ) b)] f) :
    HasDerivAt (continuousRepresentative u) (f x) x := by
  have hEq (y : ℝ) (hy : y ∈ Ioo (a:ℝ) b) :
      continuousRepresentative u y = continuousRepresentative u a + ∫ t in (a:ℝ)..y, f t := by
    let yn : ℝ≥0 := ⟨y,a.property.trans hy.1.le⟩
    have h := continuousRepresentative_ftc u a yn
    have hsub : Ioc (a:ℝ) y ⊆ Ioo (a:ℝ) b := fun t ht => ⟨ht.1,ht.2.trans_lt hy.2⟩
    have heq : (fun t => (maximalDerivative u) t) =ᵐ[volume.restrict (Ioc (a:ℝ) y)] f :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hweak
    have hi : (∫ t in (a:ℝ)..y, (maximalDerivative u) t) = ∫ t in (a:ℝ)..y, f t := by
      rw [intervalIntegral.integral_of_le hy.1.le,intervalIntegral.integral_of_le hy.1.le]
      exact integral_congr_ae heq
    change continuousRepresentative u y - continuousRepresentative u a =
      ∫ t in (a:ℝ)..y, (maximalDerivative u) t at h
    rw [hi] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have h := (hasDerivAt_const x (continuousRepresentative u a)).add
    (hf.integral_hasStrictDerivAt a x).hasDerivAt
  change HasDerivAt (fun y : ℝ => continuousRepresentative u a + ∫ t in (a:ℝ)..y, f t) _ x at h
  have hG : HasDerivAt (fun y : ℝ => continuousRepresentative u a + ∫ t in (a:ℝ)..y, f t)
      (f x) x := by simpa only [zero_add] using h
  apply hG.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact hEq y hy

end ACInstability.Continuum
