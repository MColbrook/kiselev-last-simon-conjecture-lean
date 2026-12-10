/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.BandEvaluation
public import ACInstability.Continuum.RepresentativeTranslation
public import ACInstability.Spectral.MaximalMeasure

/-! Compact energy bands exhaust the actual PVM, and the actual spatial
evaluation vectors separate each compact spectral band in L². -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap ENNReal NNReal

namespace ACInstability.Continuum.CayleyRealization

section General
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)

/-- No vector is invisible to every compact energy band. This uses actual
countable additivity of the diagonal PVM measure. -/
theorem eq_zero_of_all_bandProjection_eq_zero (f : H)
    (hf : ∀ n : ℕ, C.bandProjection (n:ℝ) f=0) : f=0 := by
  have hnull (n : ℕ) : C.realPVM.diag f (Icc (-(n:ℝ)) n)=0 :=
    (ACInstability.Spectral.pvm_diag_null_iff_projection_zero C.realPVM f _
      measurableSet_Icc).mpr (hf n)
  have hcover : (⋃ n : ℕ, Icc (-(n:ℝ)) n)=univ := by
    ext x
    simp only [mem_iUnion,mem_Icc,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_ge |x|
    exact ⟨n,(abs_le.mp hn).1,(abs_le.mp hn).2⟩
  have hmass : C.realPVM.diag f univ=0 := by
    rw [← hcover]
    exact measure_iUnion_null hnull
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← C.realPVM.diag_univ_toReal f,hmass,ENNReal.toReal_zero]

end General

section Concrete
variable {boundary : LeftBoundary} {V : BoundedRealPotential}
  (C : CayleyRealization (schrodinger boundary V))

/-- Vanishing of every spatial evaluation of a genuine band projection
forces that projection to be the zero L² vector. -/
theorem bandProjection_eq_zero_of_evaluation_inner_eq_zero
    (R : ℝ) (hR : 0 ≤ R) (f : HalfLineL2)
    (hf : ∀ x : ℝ≥0, ⟪C.bandEvaluationVector R hR x,f⟫_ℂ=0) :
    C.bandProjection R f=0 := by
  apply Lp.ext
  filter_upwards [continuousRepresentative_ae (h2ToH1 (C.bandToH2 R hR f)),
    Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=halfLineMeasure),
    ae_restrict_mem measurableSet_Ioi] with t ht hzero hpos
  have hh := hf ⟨t,hpos.le⟩
  rw [C.bandEvaluationVector_inner,traceH2At_eq_continuousRepresentative] at hh
  change continuousRepresentative (h2ToH1 (C.bandToH2 R hR f)) t=
    (C.bandProjection R f) t at ht
  change (C.bandProjection R f) t=(0:HalfLineL2) t
  exact ht.symm.trans (hh.trans hzero.symm)

/-- A spectral projection killing all compact-band evaluation vectors is
zero as an operator. The concrete maximality proof obtains this hypothesis
from the projected band ODE and its zero initial data. -/
theorem projection_eq_zero_of_kills_bandEvaluationVectors
    (S : Set ℝ) (hS : MeasurableSet S)
    (hkill : ∀ (R : ℝ) (hR : 0 ≤ R) (x : ℝ≥0),
      C.realPVM.proj S hS (C.bandEvaluationVector R hR x)=0) :
    C.realPVM.proj S hS=0 := by
  apply ContinuousLinearMap.ext
  intro f
  change C.realPVM.proj S hS f=0
  apply C.eq_zero_of_all_bandProjection_eq_zero
  intro n
  apply C.bandProjection_eq_zero_of_evaluation_inner_eq_zero (n:ℝ)
    (Nat.cast_nonneg n)
  intro x
  have hs := (C.realPVM.isSelfAdjoint_proj S hS).isSymmetric
    (C.bandEvaluationVector (n:ℝ) (Nat.cast_nonneg n) x) f
  change ⟪C.realPVM.proj S hS
      (C.bandEvaluationVector (n:ℝ) (Nat.cast_nonneg n) x),f⟫_ℂ=
    ⟪C.bandEvaluationVector (n:ℝ) (Nat.cast_nonneg n) x,C.realPVM.proj S hS f⟫_ℂ at hs
  rw [← hs,hkill,inner_zero_left]

end Concrete

end ACInstability.Continuum.CayleyRealization
