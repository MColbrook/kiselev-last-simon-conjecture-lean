/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.Green
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Exact boundary values and Schrödinger action of the actual lift `exp(-x)`. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped Topology InnerProductSpace LinearPMap

namespace ACInstability.Continuum

def boundaryLiftH2 : sobolevH2 := ⟨boundaryLift,boundaryLift_mem_H2⟩

theorem boundaryLiftH2_first : (h2FirstDerivative boundaryLiftH2:HalfLineL2) = -boundaryLift :=
  (h2_hasWeakDerivative boundaryLiftH2).unique boundaryLift_hasWeakDerivative

theorem boundaryLiftH2_second : h2SecondDerivative boundaryLiftH2 = boundaryLift := by
  have h := h2_first_hasWeakDerivative boundaryLiftH2
  rw [boundaryLiftH2_first] at h
  exact h.unique (by simpa using boundaryLift_hasWeakDerivative.smul (-1))

theorem boundaryLiftH2_trace : traceH2 boundaryLiftH2 = 1 := trace_boundaryLift

theorem boundaryLiftH2_derivativeTrace : derivativeTrace boundaryLiftH2 = -1 := by
  have heq : h2FirstDerivative boundaryLiftH2 =
      -(⟨boundaryLift,boundaryLift_mem_H1⟩ : sobolevH1) := Subtype.ext boundaryLiftH2_first
  change traceLinear (h2FirstDerivative boundaryLiftH2) = -1
  rw [heq, map_neg]
  change -trace ⟨boundaryLift,boundaryLift_mem_H1⟩ = -1
  rw [trace_boundaryLift]

theorem maximalExpression_boundaryLift (V : BoundedRealPotential) :
    maximalExpression V boundaryLiftH2 = V.operator boundaryLift - boundaryLift := by
  change -h2SecondDerivative boundaryLiftH2 + V.operator boundaryLift = _
  rw [boundaryLiftH2_second]
  abel

/-- The trace is an actual continuous complex-linear functional on the
closed first-derivative graph, which carries its graph norm. -/
def traceOnGraph : maximalDerivative.graph →L[ℂ] ℂ :=
  (innerSL ℂ boundaryLift).comp
    (((ContinuousLinearMap.fst ℂ HalfLineL2 HalfLineL2) -
      (ContinuousLinearMap.snd ℂ HalfLineL2 HalfLineL2)).comp
        maximalDerivative.graph.subtypeL)

theorem traceOnGraph_apply (u : sobolevH1) :
    traceOnGraph ⟨((u:HalfLineL2),maximalDerivative u),maximalDerivative.mem_graph u⟩ =
      trace u := rfl

end ACInstability.Continuum
