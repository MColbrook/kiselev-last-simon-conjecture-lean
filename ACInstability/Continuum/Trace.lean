/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.FirstOrderRange
public import ACInstability.Continuum.ExponentialLift

/-!
The genuine endpoint trace on `H¹(0,∞)`. The zero-boundary domain is the
graph closure of the actual compact test derivative; the decomposition
`H¹ = H¹₀ + span(exp(-x))` is proved from weak ODE classification and
the surjectivity of `D_min + 1`. The trace is an explicit integral pairing,
and its kernel and boundary Green form are proved.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap

namespace ACInstability.Continuum

theorem maximalDerivative_add_H1 (u v : sobolevH1) :
    maximalDerivative (u+v) = maximalDerivative u + maximalDerivative v :=
  maximalDerivative.toFun.map_add u v

theorem maximalDerivative_smul_H1 (c : ℂ) (u : sobolevH1) :
    maximalDerivative (c • u) = c • maximalDerivative u :=
  maximalDerivative.toFun.map_smul c u

theorem sobolevH1_decomposition (u : sobolevH1) :
    ∃ (v : sobolevH10) (c : ℂ), (u:HalfLineL2) = (v:HalfLineL2) + c • boundaryLift := by
  obtain ⟨v,hv⟩ := exists_dirichletDerivative_add_eq (maximalDerivative u + (u:HalfLineL2))
  have hDu := maximalDerivative_hasWeakDerivative u
  have hDv := maximalDerivative_hasWeakDerivative ⟨v,sobolevH10_le_H1 v.2⟩
  rw [maximalDerivative_of_H10] at hDv
  have hd : maximalDerivative u - dirichletDerivative v =
      -((u:HalfLineL2) - (v:HalfLineL2)) := by
    linear_combination (norm := module) -hv
  have hw : HasWeakDerivative ((u:HalfLineL2)-(v:HalfLineL2))
      (-((u:HalfLineL2)-(v:HalfLineL2))) := by
    simpa only [hd] using hDu.sub hDv
  obtain ⟨c,hc⟩ := weakODE_real_exponential ((u:HalfLineL2)-(v:HalfLineL2)) (-1)
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using hw)
  have heq : (u:HalfLineL2)-(v:HalfLineL2) = c • boundaryLift := by
    apply Lp.ext
    filter_upwards [hc, Lp.coeFn_smul c boundaryLift, boundaryLift_coeFn] with x hx hs hφ
    rw [hs, Pi.smul_apply, smul_eq_mul, hφ]
    exact hx
  exact ⟨v,c,by simpa only [add_comm] using sub_eq_iff_eq_add.mp heq⟩

/-- The boundary trace, written as an explicit continuous pairing in the
first-derivative graph: `∫ exp(-x) (u-u')`. -/
def trace (u : sobolevH1) : ℂ :=
  ⟪boundaryLift,(u:HalfLineL2)-maximalDerivative u⟫_ℂ

theorem trace_H10 (v : sobolevH10) : trace ⟨v,sobolevH10_le_H1 v.2⟩ = 0 := by
  have h := dirichlet_maximal_pairing v ⟨boundaryLift,boundaryLift_mem_H1⟩
  rw [maximalDerivative_boundaryLift, inner_neg_right] at h
  have he := neg_injective h
  have hc : ⟪boundaryLift,(v:HalfLineL2)⟫_ℂ =
      ⟪boundaryLift,dirichletDerivative v⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) he
  rw [trace, maximalDerivative_of_H10, inner_sub_right, hc, sub_self]

theorem boundaryLift_inner_self : ⟪boundaryLift,boundaryLift⟫_ℂ = ((1/2:ℝ):ℂ) := by
  apply Complex.ext
  · change RCLike.re ⟪boundaryLift,boundaryLift⟫_ℂ = (1/2:ℝ)
    rw [inner_self_eq_norm_sq, boundaryLift_norm_sq]
  · change RCLike.im ⟪boundaryLift,boundaryLift⟫_ℂ = 0
    exact inner_self_im _

theorem trace_boundaryLift : trace ⟨boundaryLift,boundaryLift_mem_H1⟩ = 1 := by
  rw [trace, maximalDerivative_boundaryLift, sub_neg_eq_add, inner_add_right,
    boundaryLift_inner_self]
  norm_num

theorem trace_add (u v : sobolevH1) : trace (u+v) = trace u + trace v := by
  simp only [trace, Submodule.coe_add, maximalDerivative_add_H1]
  rw [show (u:HalfLineL2)+(v:HalfLineL2) - (maximalDerivative u+maximalDerivative v) =
    ((u:HalfLineL2)-maximalDerivative u) + ((v:HalfLineL2)-maximalDerivative v) by abel,
    inner_add_right]

theorem trace_smul (c : ℂ) (u : sobolevH1) : trace (c • u) = c * trace u := by
  simp only [trace, Submodule.coe_smul, maximalDerivative_smul_H1,
    ← smul_sub, inner_smul_right]

def traceLinear : sobolevH1 →ₗ[ℂ] ℂ where
  toFun := trace
  map_add' := trace_add
  map_smul' c u := trace_smul c u

theorem trace_of_decomposition (u : sobolevH1) (v : sobolevH10) (c : ℂ)
    (hu : (u:HalfLineL2) = (v:HalfLineL2) + c • boundaryLift) : trace u = c := by
  have heq : u = (⟨v,sobolevH10_le_H1 v.2⟩ : sobolevH1) +
      c • (⟨boundaryLift,boundaryLift_mem_H1⟩ : sobolevH1) := Subtype.ext hu
  rw [heq, trace_add, trace_smul, trace_H10, trace_boundaryLift, zero_add, mul_one]

/-- Exact Dirichlet meaning of the endpoint trace. -/
theorem mem_H10_iff_trace_zero (u : sobolevH1) :
    (u:HalfLineL2) ∈ sobolevH10 ↔ trace u = 0 := by
  constructor
  · intro hu
    exact trace_H10 ⟨u,hu⟩
  · intro hz
    obtain ⟨v,c,hu⟩ := sobolevH1_decomposition u
    have hc : c = 0 := (trace_of_decomposition u v c hu).symm.trans hz
    rw [hc, zero_smul, add_zero] at hu
    rw [hu]
    exact v.2

theorem boundaryLift_not_mem_H10 : boundaryLift ∉ sobolevH10 := by
  intro h
  have hz := (mem_H10_iff_trace_zero ⟨boundaryLift,boundaryLift_mem_H1⟩).mp h
  rw [trace_boundaryLift] at hz
  exact one_ne_zero hz

/-- The full endpoint Green form for arbitrary actual `H¹` vectors. -/
theorem sobolevH1_green (u v : sobolevH1) :
    ⟪(u:HalfLineL2),maximalDerivative v⟫_ℂ +
      ⟪maximalDerivative u,(v:HalfLineL2)⟫_ℂ =
        -(starRingEnd ℂ (trace u)) * trace v := by
  obtain ⟨u0,c,hu⟩ := sobolevH1_decomposition u
  have hc := trace_of_decomposition u u0 c hu
  have heq : u = (⟨u0,sobolevH10_le_H1 u0.2⟩ : sobolevH1) +
      c • (⟨boundaryLift,boundaryLift_mem_H1⟩ : sobolevH1) := Subtype.ext hu
  have h0 := dirichlet_maximal_pairing u0 v
  have hφ : ⟪boundaryLift,maximalDerivative v⟫_ℂ +
      ⟪maximalDerivative ⟨boundaryLift,boundaryLift_mem_H1⟩,(v:HalfLineL2)⟫_ℂ =
      -trace v := by
    rw [maximalDerivative_boundaryLift, inner_neg_left, trace, inner_sub_right]
    ring
  rw [hc]
  rw [heq]
  simp only [Submodule.coe_add, Submodule.coe_smul, maximalDerivative_add_H1,
    maximalDerivative_smul_H1, inner_add_left, inner_add_right, inner_smul_left,
    maximalDerivative_of_H10]
  linear_combination h0 + (starRingEnd ℂ c) * hφ

/-- A precise graph-norm trace estimate. -/
theorem norm_trace_le (u : sobolevH1) :
    ‖trace u‖ ≤ ‖boundaryLift‖ * (‖(u:HalfLineL2)‖ + ‖maximalDerivative u‖) := by
  exact (norm_inner_le_norm boundaryLift _).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg boundaryLift))

end ACInstability.Continuum
