/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.Representative
public import ACInstability.Continuum.Translation

/-! Shifted Sobolev traces are the actual values of the canonical continuous representatives. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap NNReal BoundedContinuousFunction

namespace ACInstability.Continuum

theorem continuousRepresentative_rightShift_ae (x : ℝ≥0) (u : sobolevH1) :
    (fun t => continuousRepresentative (rightShiftH1 x u) t) =ᵐ[halfLineMeasure]
      (fun t => continuousRepresentative u ((x:ℝ)+t)) := by
  have h1 := continuousRepresentative_ae (rightShiftH1 x u)
  change (fun t => continuousRepresentative (rightShiftH1 x u) t) =ᵐ[halfLineMeasure]
    (rightShiftL2 x (u:HalfLineL2)) at h1
  have h3 := (add_halfLine_quasiMeasurePreserving x).ae_eq_comp (continuousRepresentative_ae u)
  exact (h1.trans (coeFn_rightShiftL2 x u)).trans h3.symm

theorem traceAt_eq_continuousRepresentative (x : ℝ≥0) (u : sobolevH1) :
    traceAt x u = continuousRepresentative u x := by
  have hpos : EqOn (fun t => continuousRepresentative (rightShiftH1 x u) t)
      (fun t => continuousRepresentative u ((x:ℝ)+t)) (Ioi (0:ℝ)) :=
    Measure.eqOn_open_of_ae_eq (continuousRepresentative_rightShift_ae x u) isOpen_Ioi
      (continuousRepresentative (rightShiftH1 x u)).continuous.continuousOn
      ((continuousRepresentative u).continuous.comp (continuous_const.add continuous_id)).continuousOn
  have hclosed : IsClosed {t : ℝ | continuousRepresentative (rightShiftH1 x u) t =
      continuousRepresentative u ((x:ℝ)+t)} :=
    isClosed_eq (continuousRepresentative (rightShiftH1 x u)).continuous
      ((continuousRepresentative u).continuous.comp (continuous_const.add continuous_id))
  have hzero : (0:ℝ) ∈ closure (Ioi (0:ℝ)) := by simp
  have h0 := closure_minimal hpos hclosed hzero
  change continuousRepresentative (rightShiftH1 x u) 0 =
    continuousRepresentative u ((x:ℝ)+0) at h0
  change trace (rightShiftH1 x u) = _
  rw [← continuousRepresentative_zero (rightShiftH1 x u)]
  simpa only [add_zero] using h0

theorem traceH2At_eq_continuousRepresentative (x : ℝ≥0) (u : sobolevH2) :
    traceH2At x u = continuousRepresentative (h2ToH1 u) x :=
  traceAt_eq_continuousRepresentative x (h2ToH1 u)

theorem derivativeTraceAt_eq_continuousRepresentative (x : ℝ≥0) (u : sobolevH2) :
    derivativeTraceAt x u = continuousRepresentative (h2FirstDerivative u) x :=
  traceAt_eq_continuousRepresentative x (h2FirstDerivative u)

theorem continuous_traceAt (u : sobolevH1) : Continuous (fun x : ℝ≥0 => traceAt x u) := by
  have h := (continuousRepresentative u).continuous.comp NNReal.continuous_coe
  change Continuous (fun x : ℝ≥0 => continuousRepresentative u (x:ℝ)) at h
  simpa only [traceAt_eq_continuousRepresentative] using h

end ACInstability.Continuum
