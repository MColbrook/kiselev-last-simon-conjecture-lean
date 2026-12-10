/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.RepresentativeFTC
public import ACInstability.Continuum.Green

/-! Integral equations for the actual canonical Sobolev representatives.
The potential is only bounded and measurable; no constant-cell hypothesis
or pointwise classical second derivative is used. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped NNReal LinearPMap

namespace ACInstability.Continuum

theorem BoundedRealPotential.intervalIntegrable_complex
    (V : BoundedRealPotential) (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    IntervalIntegrable (fun t => (V t:ℂ)) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  apply (integrableOn_const (C:=(V.bound:ℝ))
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) :
    IntegrableOn (fun _ : ℝ => (V.bound:ℝ)) (Ioc a b) volume).mono'
    ((Complex.continuous_ofReal.measurable.comp V.measurable).aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change ‖(V t:ℂ)‖≤(V.bound:ℝ)
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact V.abs_le t (ha.trans_lt ht.1)

theorem BoundedRealPotential.intervalIntegrable_real
    (V : BoundedRealPotential) (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    IntervalIntegrable (fun t => V t) volume a b := by
  have h := V.intervalIntegrable_complex a b ha hab
  exact ⟨h.1.re,h.2.re⟩

theorem maximalExpression_second_derivative_ae
    (V : BoundedRealPotential) (u : sobolevH2) (f : sobolevH1)
    (hEq : maximalExpression V u=(f:HalfLineL2)) :
    (fun t => (h2SecondDerivative u) t)=ᵐ[halfLineMeasure]
      (fun t => (V t:ℂ)*continuousRepresentative (h2ToH1 u) t-
        continuousRepresentative f t) := by
  have hsec : h2SecondDerivative u=V.operator u-(f:HalfLineL2) := by
    change -h2SecondDerivative u+V.operator u=(f:HalfLineL2) at hEq
    linear_combination (norm := module) -hEq
  filter_upwards [Lp.coeFn_sub (V.operator u) (f:HalfLineL2),
    V.coeFn_operator (u:HalfLineL2),
    continuousRepresentative_ae (h2ToH1 u),continuousRepresentative_ae f]
    with t hsub hop hu hf
  change continuousRepresentative (h2ToH1 u) t=(u:HalfLineL2) t at hu
  have he := congrArg (fun w : HalfLineL2 => w t) hsec
  rw [he,hsub,Pi.sub_apply,hop,← hu,← hf]

theorem maximalExpression_derivative_integral
    (V : BoundedRealPotential) (u : sobolevH2) (f : sobolevH1)
    (hEq : maximalExpression V u=(f:HalfLineL2)) (y : ℝ) (hy : 0≤y) :
    continuousRepresentative (h2FirstDerivative u) y=derivativeTrace u+
      ∫ t in (0:ℝ)..y,
        ((V t:ℂ)*continuousRepresentative (h2ToH1 u) t-
          continuousRepresentative f t) := by
  let x : ℝ≥0 := ⟨y,hy⟩
  have h := continuousRepresentative_ftc_functional (h2FirstDerivative u) x
  have hi := intervalIntegralCLM_apply_of_ae x (h2SecondDerivative u) _
    (maximalExpression_second_derivative_ae V u f hEq)
  change continuousRepresentative (h2FirstDerivative u) y-derivativeTrace u=
    intervalIntegralCLM x (h2SecondDerivative u) at h
  rw [hi] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
end ACInstability.Continuum
