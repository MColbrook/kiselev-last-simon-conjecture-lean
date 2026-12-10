/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.RepresentativeFTC
public import ACInstability.Continuum.RepresentativeTranslation

/-!
The actual weak Schrödinger equation becomes the classical first-order
system on each constant-potential cell, for canonical representatives.
The right-hand side may be an arbitrary `H¹` vector, so this applies to
bounded spectral-band operator equations as well as scalar eigen-equations.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap NNReal BoundedContinuousFunction

namespace ACInstability.Continuum

theorem maximalExpression_cell_hasDerivAt
    (V : BoundedRealPotential) (u : sobolevH2) (f : sobolevH1)
    (a b : ℝ≥0) (v : ℝ)
    (hV : ∀ t ∈ Ioo (a:ℝ) b, V t = v)
    (hEq : maximalExpression V u = (f:HalfLineL2))
    (x : ℝ) (hx : x ∈ Ioo (a:ℝ) b) :
    HasDerivAt (continuousRepresentative (h2ToH1 u))
      (continuousRepresentative (h2FirstDerivative u) x) x ∧
    HasDerivAt (continuousRepresentative (h2FirstDerivative u))
      ((v:ℂ) * continuousRepresentative (h2ToH1 u) x - continuousRepresentative f x) x := by
  refine ⟨continuousRepresentative_h2_hasDerivAt u x (a.property.trans_lt hx.1),?_⟩
  have hsec : h2SecondDerivative u = V.operator u - (f:HalfLineL2) := by
    change -h2SecondDerivative u + V.operator u = (f:HalfLineL2) at hEq
    linear_combination (norm := module) -hEq
  have hμ : volume.restrict (Ioo (a:ℝ) b) ≤ halfLineMeasure :=
    Measure.restrict_mono (fun t ht => a.property.trans_lt ht.1) le_rfl
  have hae : (fun t => (maximalDerivative (h2FirstDerivative u)) t) =ᵐ[
      volume.restrict (Ioo (a:ℝ) b)]
      (fun t => (v:ℂ) * continuousRepresentative (h2ToH1 u) t - continuousRepresentative f t) := by
    change (fun t => (h2SecondDerivative u) t) =ᵐ[_] _
    filter_upwards [ae_mono hμ (Lp.coeFn_sub (V.operator u) (f:HalfLineL2)),
      ae_mono hμ (V.coeFn_operator (u:HalfLineL2)),
      ae_mono hμ (continuousRepresentative_ae (h2ToH1 u)),
      ae_mono hμ (continuousRepresentative_ae f),ae_restrict_mem measurableSet_Ioo]
      with t hsub hop hu hf ht
    change continuousRepresentative (h2ToH1 u) t = (u:HalfLineL2) t at hu
    have he := congrArg (fun w : HalfLineL2 => w t) hsec
    rw [he,hsub,Pi.sub_apply,hop,hV t ht,← hu,← hf]
  exact continuousRepresentative_hasDerivAt_of_weak_local (h2FirstDerivative u) a b x hx
    (fun t => (v:ℂ) * continuousRepresentative (h2ToH1 u) t - continuousRepresentative f t)
    ((continuous_const.mul (continuousRepresentative (h2ToH1 u)).continuous).sub
      (continuousRepresentative f).continuous) hae

/-- Precisely the continuity and interior ODE hypotheses used in the
unit-cell observability theorem, obtained from the concrete operator equation. -/
theorem maximalExpression_cell_ode
    (V : BoundedRealPotential) (u : sobolevH2) (f : sobolevH1)
    (a b : ℝ≥0) (v : ℝ)
    (hV : ∀ t ∈ Ioo (a:ℝ) b, V t = v)
    (hEq : maximalExpression V u = (f:HalfLineL2)) :
    ContinuousOn (continuousRepresentative (h2ToH1 u)) (Icc (a:ℝ) b) ∧
    ContinuousOn (continuousRepresentative (h2FirstDerivative u)) (Icc (a:ℝ) b) ∧
    ∀ x ∈ Ioo (a:ℝ) b,
      HasDerivAt (continuousRepresentative (h2ToH1 u))
        (continuousRepresentative (h2FirstDerivative u) x) x ∧
      HasDerivAt (continuousRepresentative (h2FirstDerivative u))
        ((v:ℂ) * continuousRepresentative (h2ToH1 u) x - continuousRepresentative f x) x :=
  ⟨(continuousRepresentative (h2ToH1 u)).continuous.continuousOn,
    (continuousRepresentative (h2FirstDerivative u)).continuous.continuousOn,
    fun x hx => maximalExpression_cell_hasDerivAt V u f a b v hV hEq x hx⟩

end ACInstability.Continuum
