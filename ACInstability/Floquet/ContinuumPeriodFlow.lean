/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.WholeLineFTC
public import ACInstability.Floquet.ContinuumPeriodic
public import ACInstability.Continuum.GeneralTransferIntegral
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Genuine forward flow from any whole-line base point. Translation and
composition follow from the proved measurable-coefficient integral IVP,
not an assumed transfer law. The periodic specialization therefore acts
on actual solutions of the whole-line differential equation. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator NNReal
namespace ACInstability.Floquet

def boundedContinuumPeriodicPotential (q : ℕ) (l : ℝ) : WholeLine.BoundedRealPotential where
  toFun := continuumPeriodicPotential q l
  measurable := continuumPeriodicPotential_measurable q l
  bound := ⟨|l|,abs_nonneg l⟩
  abs_le := continuumPeriodicPotential_abs_le q l

namespace WholeLine

def forwardPotential (V : BoundedRealPotential) (a : ℝ) : Continuum.BoundedRealPotential where
  toFun t := V (a+t)
  measurable := V.measurable.comp (measurable_const.add measurable_id)
  bound := V.bound
  abs_le t _ := V.abs_le (a+t)

variable {𝕜 : Type*} [RCLike 𝕜]
local instance matrixCompleteFlow : CompleteSpace (GeneralTransfer.Mat 𝕜) := by
  let := PiLp.pseudoMetricSpaceToPi 1 (fun _ : Fin 2 => 𝕜)
  exact inferInstanceAs (CompleteSpace (Fin 2→Fin 2→𝕜))

def flow (V : BoundedRealPotential) (e : 𝕜) (a x : ℝ) : GeneralTransfer.Mat 𝕜 :=
  GeneralTransfer.algebraTransfer (forwardPotential V a) e x

theorem flow_zero (V : BoundedRealPotential) (e : 𝕜) (a : ℝ) : flow V e a 0=1 :=
  GeneralTransfer.algebraTransfer_zero (forwardPotential V a) e

theorem flow_continuousOn (V : BoundedRealPotential) (e : 𝕜) (a : ℝ) :
    ContinuousOn (flow V e a) (Ici (0:ℝ)) :=
  GeneralTransfer.algebraTransfer_continuousOn (forwardPotential V a) e

theorem flow_integral_eq (V : BoundedRealPotential) (e : 𝕜) (a x : ℝ) (hx : 0≤x) :
    flow V e a x=1+∫ s in 0..x,
      GeneralTransfer.generator (V (a+s)) e*flow V e a s :=
  GeneralTransfer.algebraTransfer_integral_eq (forwardPotential V a) e x hx

theorem flow_integrand_intervalIntegrable (V : BoundedRealPotential) (e : 𝕜)
    (a x : ℝ) (hx : 0≤x) :
    IntervalIntegrable (fun s => GeneralTransfer.generator (V (a+s)) e*flow V e a s)
      volume 0 x :=
  GeneralTransfer.algebraTransfer_integrand_intervalIntegrable (forwardPotential V a) e x hx

theorem flow_eq_of_potential_eq (V W : BoundedRealPotential) (e : 𝕜) (a b x : ℝ)
    (hx : 0≤x) (hVW : ∀ s : ℝ,0≤s → V (a+s)=W (b+s)) :
    flow V e a x=flow W e b x := by
  let U := forwardPotential V a
  have hG (t : ℝ) (ht : 0≤t) : flow W e b t=
      1+∫ s in 0..t,GeneralTransfer.coefficient U e s (flow W e b s) := by
    rw [flow_integral_eq W e b t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    have hs0 : 0≤s := (le_min le_rfl ht).trans hs.1
    change GeneralTransfer.generator (W (b+s)) e*flow W e b s=
      GeneralTransfer.generator (V (a+s)) e*flow W e b s
    rw [hVW s hs0]
  exact IntegralODE.eqOn_of_integral_eq_on_Ici (GeneralTransfer.coefficientBound_nonneg U e)
    (GeneralTransfer.coefficient U e) (GeneralTransfer.coefficient_aestronglyMeasurable U e)
    (GeneralTransfer.coefficient_ae_bound U e) 1 (flow V e a) (flow W e b)
    (flow_continuousOn V e a) (flow_continuousOn W e b)
    (fun t ht => flow_integral_eq V e a t ht) hG hx

def rightMul (R : GeneralTransfer.Mat 𝕜) : GeneralTransfer.Mat 𝕜→L[ℝ]GeneralTransfer.Mat 𝕜 :=
  (ContinuousLinearMap.mul ℝ (GeneralTransfer.Mat 𝕜)).flip R

theorem flow_add (V : BoundedRealPotential) (e : 𝕜) (a x y : ℝ)
    (hx : 0≤x) (hy : 0≤y) :
    flow V e a (x+y)=flow V e (a+x) y*flow V e a x := by
  let U := forwardPotential V (a+x)
  let A := GeneralTransfer.coefficient U e
  let F : ℝ→GeneralTransfer.Mat 𝕜 := fun t => flow V e a (x+t)
  let G : ℝ→GeneralTransfer.Mat 𝕜 := fun t => flow V e (a+x) t*flow V e a x
  have hFc : ContinuousOn F (Ici (0:ℝ)) :=
    (flow_continuousOn V e a).comp
      (continuous_const.add continuous_id).continuousOn (fun t ht => add_nonneg hx ht)
  have hGc : ContinuousOn G (Ici (0:ℝ)) :=
    (flow_continuousOn V e (a+x)).mul continuousOn_const
  have hF (t : ℝ) (ht : 0≤t) : F t=flow V e a x+∫ s in 0..t,A s (F s) := by
    have h₁ := flow_integral_eq V e a (x+t) (add_nonneg hx ht)
    have h₀ := flow_integral_eq V e a x hx
    have hd := intervalIntegral.integral_interval_sub_left
      (flow_integrand_intervalIntegrable V e a (x+t) (add_nonneg hx ht))
      (flow_integrand_intervalIntegrable V e a x hx)
    have hs : (∫ s in 0..t,GeneralTransfer.generator (V (a+(x+s))) e*flow V e a (x+s))=
        ∫ s in x..(x+t),GeneralTransfer.generator (V (a+s)) e*flow V e a s := by
      simpa only [add_zero] using intervalIntegral.integral_comp_add_left
        (fun s => GeneralTransfer.generator (V (a+s)) e*flow V e a s)
        (a:=(0:ℝ)) (b:=t) x
    change flow V e a (x+t)=flow V e a x+
      ∫ s in 0..t,GeneralTransfer.generator (V ((a+x)+s)) e*flow V e a (x+s)
    simp only [add_assoc]
    rw [hs]
    linear_combination (norm := module) h₁-h₀+hd
  have hG (t : ℝ) (ht : 0≤t) : G t=flow V e a x+∫ s in 0..t,A s (G s) := by
    have hg := congrArg (rightMul (flow V e a x)) (flow_integral_eq V e (a+x) t ht)
    rw [map_add,← (rightMul (flow V e a x)).intervalIntegral_comp_comm
      (flow_integrand_intervalIntegrable V e (a+x) t ht)] at hg
    change (flow V e (a+x) t)*flow V e a x=
      1*flow V e a x+∫ s in 0..t,
        (GeneralTransfer.generator (V ((a+x)+s)) e*flow V e (a+x) s)*flow V e a x at hg
    change (flow V e (a+x) t)*flow V e a x=
      flow V e a x+∫ s in 0..t,
        GeneralTransfer.generator (V ((a+x)+s)) e*(flow V e (a+x) s*flow V e a x)
    simpa only [one_mul,mul_assoc] using hg
  exact IntegralODE.eqOn_of_integral_eq_on_Ici (GeneralTransfer.coefficientBound_nonneg U e)
    A (GeneralTransfer.coefficient_aestronglyMeasurable U e)
    (GeneralTransfer.coefficient_ae_bound U e) (flow V e a x) F G hFc hGc hF hG hy

theorem flow_eq_constantTransfer (V : BoundedRealPotential) (e : 𝕜) (a v t : ℝ)
    (ht : 0≤t)
    (hV : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0:ℝ) t),V (a+s)=v) :
    flow V e a t=ContinuumTransfer.constantTransfer (algebraMap ℝ 𝕜 v) e t := by
  let U := forwardPotential V a
  let A := GeneralTransfer.coefficient U e
  let Q := ContinuumTransfer.constantTransfer (algebraMap ℝ 𝕜 v) e
  have hQ (s : ℝ) (hs : s∈Icc (0:ℝ) t) :
      Q s=1+∫ r in 0..s,A r (Q r) := by
    have hc : Continuous (fun r => ContinuumTransfer.generator (algebraMap ℝ 𝕜 v) e*Q r) :=
      continuous_const.mul (ContinuumTransfer.constantTransfer_continuous _ _)
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _hr => ContinuumTransfer.constantTransfer_hasDerivAt (algebraMap ℝ 𝕜 v) e r)
      (hc.intervalIntegrable 0 s)
    rw [ContinuumTransfer.constantTransfer_zero] at hf
    have hreplace : (∫ r in 0..s,A r (Q r))=
        ∫ r in 0..s,ContinuumTransfer.generator (algebraMap ℝ 𝕜 v) e*Q r := by
      apply intervalIntegral.integral_congr_ae
      have hv := (ae_restrict_iff' measurableSet_Icc).mp hV
      filter_upwards [hv] with r hr hrs
      have hrs' : r∈Icc (0:ℝ) t :=
        ⟨le_of_lt (lt_of_le_of_lt (le_min le_rfl hs.1) hrs.1),
          (le_trans hrs.2 (max_le ht hs.2))⟩
      change GeneralTransfer.generator (V (a+r)) e*Q r=_
      rw [hr hrs']
      rfl
    rw [hreplace,hf]
    change Q s=1+(Q s-1)
    abel
  exact IntegralODE.eqOn_of_integral_eq ht (GeneralTransfer.coefficientBound_nonneg U e)
    A (IntegralODE.coefficient_measurable_Icc A
      (GeneralTransfer.coefficient_aestronglyMeasurable U e) t)
    (IntegralODE.coefficient_norm_Icc A (GeneralTransfer.coefficient_ae_bound U e) t)
    1 (flow V e a) Q ((flow_continuousOn V e a).mono (fun _ hs => hs.1))
    (ContinuumTransfer.constantTransfer_continuous _ _).continuousOn
    (fun s hs => flow_integral_eq V e a s hs.1) hQ ⟨ht,le_rfl⟩
end WholeLine
end ACInstability.Floquet
