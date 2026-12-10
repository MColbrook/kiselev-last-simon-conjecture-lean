/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.Trace
public import ACInstability.Continuum.RobinAction

/-!
Second-order Sobolev traces and Green's identity for the actual half-line
Schrödinger expression. The previously intrinsic Dirichlet/Robin domains
are proved equivalent to their usual trace equations.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap

namespace ACInstability.Continuum

def h2ToH1 : sobolevH2 →ₗ[ℂ] sobolevH1 :=
  Submodule.inclusion (pmapMul_domain_le maximalDerivative maximalDerivative)

theorem h2_derivative_mem_H1 (u : sobolevH2) :
    maximalDerivative (h2ToH1 u) ∈ sobolevH1 := by
  obtain ⟨hu,hg⟩ := (mem_domain_pmapMul_iff maximalDerivative maximalDerivative
    (u:HalfLineL2)).mp u.2
  exact hg

def h2FirstDerivative : sobolevH2 →ₗ[ℂ] sobolevH1 where
  toFun u := ⟨maximalDerivative (h2ToH1 u),h2_derivative_mem_H1 u⟩
  map_add' u v := by
    apply Subtype.ext
    change maximalDerivative (h2ToH1 (u+v)) = _
    rw [map_add, maximalDerivative_add_H1]
    rfl
  map_smul' c u := by
    apply Subtype.ext
    change maximalDerivative (h2ToH1 (c • u)) = _
    rw [map_smul, maximalDerivative_smul_H1]
    rfl

def h2SecondDerivative : sobolevH2 →ₗ[ℂ] HalfLineL2 :=
  maximalDerivative.toFun.comp h2FirstDerivative

def traceH2 : sobolevH2 →ₗ[ℂ] ℂ := traceLinear.comp h2ToH1

def derivativeTrace : sobolevH2 →ₗ[ℂ] ℂ := traceLinear.comp h2FirstDerivative

theorem h2_hasWeakDerivative (u : sobolevH2) :
    HasWeakDerivative (u:HalfLineL2) (h2FirstDerivative u:HalfLineL2) :=
  maximalDerivative_hasWeakDerivative (h2ToH1 u)

theorem h2_first_hasWeakDerivative (u : sobolevH2) :
    HasWeakDerivative (h2FirstDerivative u:HalfLineL2) (h2SecondDerivative u) :=
  maximalDerivative_hasWeakDerivative (h2FirstDerivative u)

/-- Full second Green identity, with the complex inner product conjugate
linear in its first argument. -/
theorem sobolevH2_green (u v : sobolevH2) :
    ⟪(u:HalfLineL2),-h2SecondDerivative v⟫_ℂ -
      ⟪-h2SecondDerivative u,(v:HalfLineL2)⟫_ℂ =
      starRingEnd ℂ (traceH2 u) * derivativeTrace v -
        starRingEnd ℂ (derivativeTrace u) * traceH2 v := by
  have h1 := sobolevH1_green (h2ToH1 u) (h2FirstDerivative v)
  have h2 := sobolevH1_green (h2FirstDerivative u) (h2ToH1 v)
  change ⟪(u:HalfLineL2),h2SecondDerivative v⟫_ℂ +
    ⟪(h2FirstDerivative u:HalfLineL2),(h2FirstDerivative v:HalfLineL2)⟫_ℂ =
    -(starRingEnd ℂ (traceH2 u)) * derivativeTrace v at h1
  change ⟪(h2FirstDerivative u:HalfLineL2),(h2FirstDerivative v:HalfLineL2)⟫_ℂ +
    ⟪h2SecondDerivative u,(v:HalfLineL2)⟫_ℂ =
    -(starRingEnd ℂ (derivativeTrace u)) * traceH2 v at h2
  simp only [inner_neg_right, inner_neg_left]
  linear_combination -h1 + h2

def maximalExpression (V : BoundedRealPotential) : sobolevH2 →ₗ[ℂ] HalfLineL2 :=
  -h2SecondDerivative + V.operator.toLinearMap.comp sobolevH2.subtype

theorem maximalExpression_green (V : BoundedRealPotential) (u v : sobolevH2) :
    ⟪(u:HalfLineL2),maximalExpression V v⟫_ℂ -
      ⟪maximalExpression V u,(v:HalfLineL2)⟫_ℂ =
      starRingEnd ℂ (traceH2 u) * derivativeTrace v -
        starRingEnd ℂ (derivativeTrace u) * traceH2 v := by
  have h := sobolevH2_green u v
  have hp := V.operator_isSelfAdjoint.isSymmetric (u:HalfLineL2) (v:HalfLineL2)
  change ⟪(u:HalfLineL2),-h2SecondDerivative v + V.operator v⟫_ℂ -
    ⟪-h2SecondDerivative u + V.operator u,(v:HalfLineL2)⟫_ℂ = _
  rw [inner_add_right, inner_add_left]
  linear_combination h - hp

theorem schrodinger_domain_le_H2 (boundary : LeftBoundary) (V : BoundedRealPotential) :
    (schrodinger boundary V).domain ≤ sobolevH2 := by
  intro u hu
  cases boundary with
  | dirichlet => exact ((mem_dirichletSchrodinger_domain_iff V u).mp hu).2
  | robin b => exact ((mem_robinSchrodinger_domain_iff b V u).mp hu).2.1

def schrodingerToH2 (boundary : LeftBoundary) (V : BoundedRealPotential) :
    (schrodinger boundary V).domain →ₗ[ℂ] sobolevH2 :=
  Submodule.inclusion (schrodinger_domain_le_H2 boundary V)

theorem schrodinger_eq_maximalExpression (boundary : LeftBoundary) (V : BoundedRealPotential)
    (u : (schrodinger boundary V).domain) :
    schrodinger boundary V u = maximalExpression V (schrodingerToH2 boundary V u) := by
  let w := schrodingerToH2 boundary V u
  obtain ⟨f,h,huf,hfh,ha⟩ := schrodinger_action boundary V u
  have hf : f = (h2FirstDerivative w:HalfLineL2) := huf.unique (h2_hasWeakDerivative w)
  rw [hf] at hfh
  have hh : h = h2SecondDerivative w := hfh.unique (h2_first_hasWeakDerivative w)
  rw [hh] at ha
  exact ha

theorem mem_dirichletSchrodinger_iff_trace (V : BoundedRealPotential) (u : sobolevH2) :
    (u:HalfLineL2) ∈ (dirichletSchrodinger V).domain ↔ traceH2 u = 0 := by
  rw [mem_dirichletSchrodinger_domain_iff]
  constructor
  · intro hu
    exact (mem_H10_iff_trace_zero (h2ToH1 u)).mp hu.1
  · intro hz
    exact ⟨(mem_H10_iff_trace_zero (h2ToH1 u)).mpr hz,u.2⟩

/-- The actual Robin realization has exactly `u'(0)=b u(0)` in the
canonical Sobolev trace sense. -/
theorem mem_robinSchrodinger_iff_trace (b : ℝ) (V : BoundedRealPotential) (u : sobolevH2) :
    (u:HalfLineL2) ∈ (robinSchrodinger b V).domain ↔
      derivativeTrace u = (b:ℂ) * traceH2 u := by
  let g : sobolevH1 := h2FirstDerivative u - (b:ℂ) • h2ToH1 u
  have hg : trace g = derivativeTrace u - (b:ℂ) * traceH2 u := by
    change traceLinear (h2FirstDerivative u - (b:ℂ) • h2ToH1 u) = _
    rw [map_sub, map_smul]
    rfl
  constructor
  · intro hu
    obtain ⟨h1,h2,hbc⟩ := (mem_robinSchrodinger_domain_iff b V u).mp hu
    have hz : trace g = 0 := (mem_H10_iff_trace_zero g).mp hbc
    rw [hg] at hz
    exact sub_eq_zero.mp hz
  · intro hz
    apply (mem_robinSchrodinger_domain_iff b V u).mpr
    refine ⟨(h2ToH1 u).2,u.2,?_⟩
    apply (mem_H10_iff_trace_zero g).mpr
    rw [hg, hz, sub_self]

end ACInstability.Continuum
