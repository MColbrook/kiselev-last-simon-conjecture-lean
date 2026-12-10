/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.PointwiseBound
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
Actual bounded continuous representatives of zero-boundary `H¹` functions,
constructed by extending the test-function inclusion along its dense graph.
The continuous representative is proved equal to the original `L²` class
almost everywhere, and vanishes on the nonpositive real axis.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap BoundedContinuousFunction

namespace ACInstability.Continuum

def pmapGraphEmbedding (T : HalfLineL2 →ₗ.[ℂ] HalfLineL2) :
    T.domain →ₗ[ℂ] T.graph :=
  (T.domain.subtype.prod T.toFun).codRestrict T.graph (fun u => T.mem_graph u)

def testGraphEmbedding : HalfLineTest →ₗ[ℂ] dirichletDerivative.graph :=
  (testToL2.prod (testToL2.comp testDerivative.toLinearMap)).codRestrict
    dirichletDerivative.graph (fun φ => by
      apply LinearPMap.le_graph_of_le testDerivativePMap.le_closure
      have h := testDerivativePMap.mem_graph
        ⟨testToL2 φ,testToL2_mem_testDerivative_domain φ⟩
      rwa [testDerivativePMap_apply] at h)

theorem testGraphEmbedding_dense : DenseRange testGraphEmbedding := by
  intro p
  have hp : (p:HalfLineL2 × HalfLineL2) ∈
      closure (testDerivativePMap.graph : Set (HalfLineL2 × HalfLineL2)) := by
    rw [← Submodule.topologicalClosure_coe,
      testDerivativePMap_closable.graph_closure_eq_closure_graph]
    exact p.2
  obtain ⟨q,hq,hlim⟩ := mem_closure_iff_seq_limit.mp hp
  have hex (n : ℕ) : ∃ φ : HalfLineTest,
      (testToL2 φ,testToL2 (testDerivative φ)) = q n := by
    obtain ⟨u,hu,hy⟩ := testDerivativePMap.mem_graph_iff.mp (hq n)
    obtain ⟨φ,hφ⟩ := u.2
    have heq : u = ⟨testToL2 φ,testToL2_mem_testDerivative_domain φ⟩ :=
      Subtype.ext hφ.symm
    refine ⟨φ,Prod.ext (hφ.trans hu) ?_⟩
    rwa [heq,testDerivativePMap_apply] at hy
  choose φ hφ using hex
  have hraw : Tendsto
      (fun n => ((testGraphEmbedding (φ n):dirichletDerivative.graph):HalfLineL2 × HalfLineL2))
      atTop (𝓝 (p:HalfLineL2 × HalfLineL2)) := by
    change Tendsto (fun n => (testToL2 (φ n),testToL2 (testDerivative (φ n)))) _ _
    simpa only [hφ] using hlim
  have ht : Tendsto (fun n => testGraphEmbedding (φ n)) atTop (𝓝 p) :=
    tendsto_subtype_rng.mpr hraw
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => mem_range_self (φ n))

theorem testGraphEmbedding_bounded (φ : HalfLineTest) :
    ‖TestFunction.toBoundedContinuousFunctionCLM ℂ φ‖ ≤ 2 * ‖testGraphEmbedding φ‖ := by
  apply (test_boundedContinuous_norm_le φ).trans
  change ‖testToL2 φ‖ + ‖testToL2 (testDerivative φ)‖ ≤
    2 * ‖(testToL2 φ,testToL2 (testDerivative φ))‖
  have h1 := norm_fst_le (testToL2 φ,testToL2 (testDerivative φ))
  have h2 := norm_snd_le (testToL2 φ,testToL2 (testDerivative φ))
  linarith

def zeroRepresentativeGraph : dirichletDerivative.graph →L[ℂ] (ℝ →ᵇ ℂ) :=
  (TestFunction.toBoundedContinuousFunctionCLM ℂ : HalfLineTest →L[ℂ] (ℝ →ᵇ ℂ)).toLinearMap.extendOfNorm
    testGraphEmbedding

theorem zeroRepresentativeGraph_test (φ : HalfLineTest) :
    zeroRepresentativeGraph (testGraphEmbedding φ) =
      TestFunction.toBoundedContinuousFunctionCLM ℂ φ :=
  LinearMap.extendOfNorm_eq testGraphEmbedding_dense ⟨2,testGraphEmbedding_bounded⟩ φ

theorem zeroRepresentativeGraph_bound (p : dirichletDerivative.graph) :
    ‖zeroRepresentativeGraph p‖ ≤ 2 * ‖p‖ :=
  LinearMap.norm_extendOfNorm_apply_le testGraphEmbedding_dense 2 testGraphEmbedding_bounded p

theorem zeroRepresentativeGraph_left (p : dirichletDerivative.graph) (x : ℝ) (hx : x ≤ 0) :
    zeroRepresentativeGraph p x = 0 := by
  refine testGraphEmbedding_dense.induction ?_ ?_ p
  · rintro q ⟨φ,rfl⟩
    rw [zeroRepresentativeGraph_test]
    exact φ.zero_on_compl (not_lt.mpr hx)
  · exact isClosed_eq
      ((BoundedContinuousFunction.evalCLM ℂ x).continuous.comp zeroRepresentativeGraph.continuous)
      continuous_const

theorem zeroRepresentativeGraph_ae (p : dirichletDerivative.graph) :
    zeroRepresentativeGraph p =ᵐ[halfLineMeasure] (p:HalfLineL2 × HalfLineL2).1 := by
  obtain ⟨q,hq,hlim⟩ := mem_closure_iff_seq_limit.mp (testGraphEmbedding_dense p)
  choose φ hφ using hq
  have ht : Tendsto (fun n => testGraphEmbedding (φ n)) atTop (𝓝 p) := by
    simpa only [hφ] using hlim
  have hLp : Tendsto (fun n => testToL2 (φ n)) atTop
      (𝓝 (p:HalfLineL2 × HalfLineL2).1) :=
    ((continuous_fst.comp continuous_subtype_val).tendsto p).comp ht
  obtain ⟨ns,hns,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  have hBCF : Tendsto (fun n => TestFunction.toBoundedContinuousFunctionCLM ℂ (φ n))
      atTop (𝓝 (zeroRepresentativeGraph p)) := by
    simpa only [Function.comp_def,zeroRepresentativeGraph_test] using
      zeroRepresentativeGraph.continuous.continuousAt.tendsto.comp ht
  have htest : ∀ᵐ x ∂halfLineMeasure, ∀ n : ℕ, testToL2 (φ n) x = φ n x :=
    ae_all_iff.mpr (fun n => coeFn_testToL2 (φ n))
  filter_upwards [hae,htest] with x hx htestx
  have hpoint : Tendsto (fun n => φ n x) atTop (𝓝 (zeroRepresentativeGraph p x)) :=
    ((BoundedContinuousFunction.evalCLM ℂ x).continuous.continuousAt.tendsto).comp hBCF
  have hsub : Tendsto (fun i => testToL2 (φ (ns i)) x) atTop
      (𝓝 (zeroRepresentativeGraph p x)) :=
    ((hpoint.comp hns.tendsto_atTop).congr (fun i => (htestx (ns i)).symm))
  exact tendsto_nhds_unique hsub hx

def zeroRepresentative (u : sobolevH10) : ℝ →ᵇ ℂ :=
  zeroRepresentativeGraph (pmapGraphEmbedding dirichletDerivative u)

theorem zeroRepresentative_ae (u : sobolevH10) :
    zeroRepresentative u =ᵐ[halfLineMeasure] (u:HalfLineL2) :=
  zeroRepresentativeGraph_ae (pmapGraphEmbedding dirichletDerivative u)

theorem zeroRepresentative_left (u : sobolevH10) (x : ℝ) (hx : x ≤ 0) :
    zeroRepresentative u x = 0 :=
  zeroRepresentativeGraph_left (pmapGraphEmbedding dirichletDerivative u) x hx

end ACInstability.Continuum
