/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.H2Graph
public import ACInstability.Continuum.RepresentativeHolder
public import ACInstability.Continuum.RepresentativeTranslation
public import ACInstability.Continuum.SpectralResolvent
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Actual resolvents map the L² unit ball to a uniformly bounded H² family.
The canonical representatives therefore form a relatively compact family
on every finite closed spatial interval, by Mathlib's Arzelà–Ascoli theorem.
No compactness of the full half-line resolvent is asserted. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap NNReal BoundedContinuousFunction

namespace ACInstability.Continuum

theorem continuousRepresentative_norm_le_H1 (u : sobolevH1) :
    ‖continuousRepresentative u‖ ≤ ‖boundaryLift‖*(‖(u:HalfLineL2)‖+‖maximalDerivative u‖) := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  rcases le_total 0 x with hx | hx
  · have hh := norm_traceAt_le ⟨x,hx⟩ u
    rw [traceAt_eq_continuousRepresentative] at hh
    exact hh
  · rw [continuousRepresentative_left u x hx]
    exact norm_trace_le u

theorem continuousRepresentative_norm_le_H2 (u : sobolevH2) :
    ‖continuousRepresentative (h2ToH1 u)‖ ≤
      ‖boundaryLift‖*(3*‖(u:HalfLineL2)‖+2*‖h2SecondDerivative u‖) := by
  exact (continuousRepresentative_norm_le_H1 (h2ToH1 u)).trans
    (mul_le_mul_of_nonneg_left
      (by change ‖(u:HalfLineL2)‖+‖(h2FirstDerivative u:HalfLineL2)‖ ≤ _
          linarith [norm_h2FirstDerivative_le_graph u]) (norm_nonneg boundaryLift))

def restrictBoundedLinear (s : Set ℝ) : (ℝ →ᵇ ℂ) →ₗ[ℂ] (s →ᵇ ℂ) where
  toFun F := F.domRestrict s
  map_add' F G := by ext x; rfl
  map_smul' c F := by ext x; rfl

theorem restrictBoundedLinear_norm_le (s : Set ℝ) (F : ℝ →ᵇ ℂ) :
    ‖restrictBoundedLinear s F‖ ≤ ‖F‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr
  intro x
  exact F.norm_coe_le_norm x

def restrictBounded (s : Set ℝ) : (ℝ →ᵇ ℂ) →L[ℂ] (s →ᵇ ℂ) :=
  (restrictBoundedLinear s).mkContinuous 1 (fun F => by
    simpa only [one_mul] using restrictBoundedLinear_norm_le s F)

namespace CayleyRealization
variable {boundary : LeftBoundary} {V : BoundedRealPotential}
  (C : CayleyRealization (schrodinger boundary V))

def resolventToH2 (z : ℂ) (hz : z.im ≠ 0) : HalfLineL2 →ₗ[ℂ] sobolevH2 :=
  (schrodingerToH2 boundary V).comp
    ((C.resolventOperator z hz).toLinearMap.codRestrict _ (C.resolventOperator_mem_domain z hz))

@[simp] theorem resolventToH2_coe (z : ℂ) (hz : z.im ≠ 0) (f : HalfLineL2) :
    (C.resolventToH2 z hz f:HalfLineL2)=C.resolventOperator z hz f := rfl

def resolventSecondBound (z : ℂ) (hz : z.im ≠ 0) : ℝ :=
  (V.bound:ℝ)*‖C.resolventOperator z hz‖+1+‖z‖*‖C.resolventOperator z hz‖

def resolventDerivativeBound (z : ℂ) (hz : z.im ≠ 0) : ℝ :=
  2*(‖C.resolventOperator z hz‖+C.resolventSecondBound z hz)

def resolventValueBound (z : ℂ) (hz : z.im ≠ 0) : ℝ :=
  ‖boundaryLift‖*(3*‖C.resolventOperator z hz‖+2*C.resolventSecondBound z hz)

theorem resolventSecondBound_nonneg (z : ℂ) (hz : z.im ≠ 0) :
    0 ≤ C.resolventSecondBound z hz := by unfold resolventSecondBound; positivity

theorem resolventDerivativeBound_nonneg (z : ℂ) (hz : z.im ≠ 0) :
    0 ≤ C.resolventDerivativeBound z hz := by
  unfold resolventDerivativeBound
  exact mul_nonneg (by norm_num) (add_nonneg (norm_nonneg _) (C.resolventSecondBound_nonneg z hz))

theorem resolventValueBound_nonneg (z : ℂ) (hz : z.im ≠ 0) :
    0 ≤ C.resolventValueBound z hz := by
  unfold resolventValueBound
  exact mul_nonneg (norm_nonneg _) (add_nonneg
    (mul_nonneg (by norm_num) (norm_nonneg _))
    (mul_nonneg (by norm_num) (C.resolventSecondBound_nonneg z hz)))

theorem resolventToH2_second (z : ℂ) (hz : z.im ≠ 0) (f : HalfLineL2) :
    h2SecondDerivative (C.resolventToH2 z hz f)=
      V.operator (C.resolventOperator z hz f)-f-z • C.resolventOperator z hz f := by
  have hh := C.resolventOperator_rightInverse z hz f
  rw [schrodinger_eq_maximalExpression] at hh
  change (-h2SecondDerivative (C.resolventToH2 z hz f)+
    V.operator (C.resolventOperator z hz f))-z • C.resolventOperator z hz f=f at hh
  linear_combination (norm := module) -hh

theorem resolventToH2_second_norm_le (z : ℂ) (hz : z.im ≠ 0) (f : HalfLineL2) :
    ‖h2SecondDerivative (C.resolventToH2 z hz f)‖ ≤ C.resolventSecondBound z hz*‖f‖ := by
  rw [C.resolventToH2_second z hz f]
  have hR := (C.resolventOperator z hz).le_opNorm f
  have hV : ‖V.operator (C.resolventOperator z hz f)‖ ≤
      (V.bound:ℝ)*‖C.resolventOperator z hz‖*‖f‖ := by
    exact ((V.operator.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right V.norm_operator_le (norm_nonneg _))).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hR V.bound.coe_nonneg])
  have hZ := mul_le_mul_of_nonneg_left hR (norm_nonneg z)
  have hh := (norm_sub_le (V.operator (C.resolventOperator z hz f)-f)
    (z • C.resolventOperator z hz f)).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  rw [norm_smul] at hh
  unfold resolventSecondBound
  nlinarith

theorem resolventToH2_derivative_norm_le (z : ℂ) (hz : z.im ≠ 0) (f : HalfLineL2) :
    ‖(h2FirstDerivative (C.resolventToH2 z hz f):HalfLineL2)‖ ≤
      C.resolventDerivativeBound z hz*‖f‖ := by
  apply (norm_h2FirstDerivative_le_graph (C.resolventToH2 z hz f)).trans
  have hR := (C.resolventOperator z hz).le_opNorm f
  have hD := C.resolventToH2_second_norm_le z hz f
  change 2*(‖C.resolventOperator z hz f‖+‖h2SecondDerivative (C.resolventToH2 z hz f)‖) ≤ _
  unfold resolventDerivativeBound
  nlinarith

theorem resolventToH2_representative_norm_le (z : ℂ) (hz : z.im ≠ 0) (f : HalfLineL2) :
    ‖continuousRepresentative (h2ToH1 (C.resolventToH2 z hz f))‖ ≤
      C.resolventValueBound z hz*‖f‖ := by
  apply (continuousRepresentative_norm_le_H2 (C.resolventToH2 z hz f)).trans
  have hbound : 3*‖(C.resolventToH2 z hz f:HalfLineL2)‖+
      2*‖h2SecondDerivative (C.resolventToH2 z hz f)‖ ≤
      3*(‖C.resolventOperator z hz‖*‖f‖)+2*(C.resolventSecondBound z hz*‖f‖) := by
    rw [C.resolventToH2_coe]
    linarith [(C.resolventOperator z hz).le_opNorm f,C.resolventToH2_second_norm_le z hz f]
  calc
    _ ≤ ‖boundaryLift‖*(3*(‖C.resolventOperator z hz‖*‖f‖)+
        2*(C.resolventSecondBound z hz*‖f‖)) :=
      mul_le_mul_of_nonneg_left hbound (norm_nonneg boundaryLift)
    _ = _ := by unfold resolventValueBound; ring

def resolventRepresentativeLinear (z : ℂ) (hz : z.im ≠ 0) :
    HalfLineL2 →ₗ[ℂ] (ℝ →ᵇ ℂ) :=
  continuousRepresentativeLinear.comp (h2ToH1.comp (C.resolventToH2 z hz))

def resolventRepresentative (z : ℂ) (hz : z.im ≠ 0) : HalfLineL2 →L[ℂ] (ℝ →ᵇ ℂ) :=
  (C.resolventRepresentativeLinear z hz).mkContinuous
    (C.resolventValueBound z hz) (C.resolventToH2_representative_norm_le z hz)

def resolventRestricted (z : ℂ) (hz : z.im ≠ 0) (L : ℝ≥0) :
    HalfLineL2 →L[ℂ] (Icc (0:ℝ) L →ᵇ ℂ) :=
  (restrictBounded (Icc (0:ℝ) L)).comp (C.resolventRepresentative z hz)

theorem resolventRestricted_apply (z : ℂ) (hz : z.im ≠ 0) (L : ℝ≥0)
    (f : HalfLineL2) (x : Icc (0:ℝ) L) :
    C.resolventRestricted z hz L f x=
      continuousRepresentative (h2ToH1 (C.resolventToH2 z hz f)) (x:ℝ) := rfl

theorem resolventRestricted_norm_sub_le (z : ℂ) (hz : z.im ≠ 0) (L : ℝ≥0)
    (f : HalfLineL2) (x y : Icc (0:ℝ) L) :
    dist (C.resolventRestricted z hz L f x) (C.resolventRestricted z hz L f y) ≤
      Real.sqrt (dist x y)*(C.resolventDerivativeBound z hz*‖f‖) := by
  have hh := continuousRepresentative_norm_sub_le (h2ToH1 (C.resolventToH2 z hz f))
    ⟨(y:ℝ),y.2.1⟩ ⟨(x:ℝ),x.2.1⟩
  change ‖continuousRepresentative (h2ToH1 (C.resolventToH2 z hz f)) (x:ℝ)-
    continuousRepresentative (h2ToH1 (C.resolventToH2 z hz f)) (y:ℝ)‖ ≤
      Real.sqrt (|(x:ℝ)-y|)*‖(h2FirstDerivative (C.resolventToH2 z hz f):HalfLineL2)‖ at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left
    (C.resolventToH2_derivative_norm_le z hz f) (Real.sqrt_nonneg (|(x:ℝ)-y|)))
  simpa only [resolventRestricted_apply,dist_eq_norm,Subtype.dist_eq,Real.dist_eq,
    Real.norm_eq_abs] using hb

/-- Compactness is local in space and concerns the actual unbounded resolvent. -/
theorem resolventRestricted_isCompactOperator (z : ℂ) (hz : z.im ≠ 0) (L : ℝ≥0) :
    IsCompactOperator (C.resolventRestricted z hz L) := by
  let A := C.resolventRestricted z hz L '' Metric.closedBall (0:HalfLineL2) 1
  have hval (F : Icc (0:ℝ) L →ᵇ ℂ) (x : Icc (0:ℝ) L) (hF : F ∈ A) :
      F x ∈ Metric.closedBall (0:ℂ) (C.resolventValueBound z hz) := by
    obtain ⟨f,hf,rfl⟩ := hF
    have hf' : ‖f‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hf
    have hh := C.resolventToH2_representative_norm_le z hz f
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ((continuousRepresentative (h2ToH1 (C.resolventToH2 z hz f))).norm_coe_le_norm x).trans
      (hh.trans (by nlinarith [C.resolventValueBound_nonneg z hz]))
  have hmod (x y : Icc (0:ℝ) L) (F : A) :
      dist (F.1 x) (F.1 y) ≤ Real.sqrt (dist x y)*C.resolventDerivativeBound z hz := by
    obtain ⟨f,hf,hF⟩ := F.2
    rw [← hF]
    have hf' : ‖f‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hf
    have hb : C.resolventDerivativeBound z hz*‖f‖ ≤ C.resolventDerivativeBound z hz := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hf'
        (C.resolventDerivativeBound_nonneg z hz)
    exact (C.resolventRestricted_norm_sub_le z hz L f x y).trans
      (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (dist x y)))
  have hlim : Tendsto (fun r : ℝ => Real.sqrt r*C.resolventDerivativeBound z hz) (nhds 0) (nhds 0) := by
    simpa only [Real.sqrt_zero,zero_mul] using
      ((Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).mul_const
        (C.resolventDerivativeBound z hz)).tendsto
  have hequi : Equicontinuous ((↑) : A → Icc (0:ℝ) L → ℂ) :=
    (Metric.uniformEquicontinuous_of_continuity_modulus _ hlim _ hmod).equicontinuous
  have hc : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0:ℂ) (C.resolventValueBound z hz))
    (isCompact_closedBall _ _) A hval hequi
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall
    (C.resolventRestricted z hz L).toLinearMap (by norm_num : (0:ℝ)<1)).mpr hc

end CayleyRealization
end ACInstability.Continuum
