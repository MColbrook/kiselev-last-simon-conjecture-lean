/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.TestIntegrationByParts
public import ACInstability.Continuum.ClosedProduct

/-!
# The concrete self-adjoint Dirichlet Schrödinger realization

Start with ordinary differentiation on `C_c^∞(0,∞)`, constructed and shown
dense in the preceding modules. Its graph closure is the minimal derivative,
whose domain is the zero-boundary Sobolev space `H¹_0`. The negative adjoint
is the maximal weak derivative. The positive self-adjoint product `D†D`
therefore acts by the negative second weak derivative, on `H² ∩ H¹_0`.
Adding the actual bounded real-potential multiplier gives the Dirichlet
Schrödinger operator, with proved self-adjointness and form domination.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace LinearPMap Distributions ContDiff

namespace ACInstability.Continuum

/-- Negating a closed partial linear operator preserves its closed graph. -/
theorem isClosed_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →ₗ.[ℂ] H} (hA : A.IsClosed) : (-A).IsClosed := by
  have hgraph : ((-A).graph : Set (H × H)) =
      (fun p : H × H => (p.1, -p.2)) ⁻¹' (A.graph : Set (H × H)) := by
    ext ⟨x,y⟩
    change (x,y) ∈ (-A).graph ↔ (x,-y) ∈ A.graph
    rw [(-A).mem_graph_iff, A.mem_graph_iff]
    simp only [LinearPMap.neg_apply, neg_eq_iff_eq_neg]
    constructor <;> rintro ⟨z,hz,he⟩ <;> exact ⟨⟨z,z.2⟩,hz,he⟩
  change _root_.IsClosed ((-A).graph : Set (H × H))
  rw [hgraph]
  exact hA.preimage (continuous_fst.prodMk continuous_snd.neg)

theorem testDerivativePMap_le_negative_adjoint :
    testDerivativePMap ≤ -(testDerivativePMap†) := by
  have hle := testDerivativePMap_formalAdjoint.le_adjoint testDerivativePMap_dense
  refine ⟨hle.1, fun x y hxy => ?_⟩
  have he : -testDerivativePMap x = testDerivativePMap† y := hle.2 hxy
  exact (neg_eq_iff_eq_neg).mp he

/-- The actual ordinary derivative on the test domain is closable. -/
theorem testDerivativePMap_closable : testDerivativePMap.IsClosable :=
  (isClosed_neg (LinearPMap.adjoint_isClosed testDerivativePMap_dense)).isClosable.leIsClosable
    testDerivativePMap_le_negative_adjoint

/-- The minimal derivative: the graph closure of ordinary differentiation on
smooth functions compactly supported strictly inside `(0,∞)`. -/
def dirichletDerivative : HalfLineL2 →ₗ.[ℂ] HalfLineL2 := testDerivativePMap.closure

theorem dirichletDerivative_isClosed : dirichletDerivative.IsClosed :=
  testDerivativePMap_closable.closure_isClosed

theorem dirichletDerivative_dense : HasDenseDomain dirichletDerivative :=
  hasDenseDomain_closure testDerivativePMap_dense testDerivativePMap_closable

/-- The maximal distributional derivative, the negative adjoint of the
minimal derivative. Its weak-derivative meaning is made explicit below. -/
def maximalDerivative : HalfLineL2 →ₗ.[ℂ] HalfLineL2 := -(dirichletDerivative†)

theorem dirichletDerivative_adjoint_eq : dirichletDerivative† = testDerivativePMap† :=
  adjoint_closure_eq_adjoint testDerivativePMap_dense testDerivativePMap_closable

theorem maximalDerivative_eq : maximalDerivative = -(testDerivativePMap†) := by
  rw [maximalDerivative, dirichletDerivative_adjoint_eq]

theorem maximalDerivative_isClosed : maximalDerivative.IsClosed :=
  isClosed_neg (LinearPMap.adjoint_isClosed dirichletDerivative_dense)

/-- The zero-boundary derivative is a restriction of the maximal weak derivative. -/
theorem dirichletDerivative_le_maximal : dirichletDerivative ≤ maximalDerivative := by
  rw [maximalDerivative_eq]
  exact closure_le_of_isClosed testDerivativePMap_closable
    testDerivativePMap_le_negative_adjoint
    (isClosed_neg (LinearPMap.adjoint_isClosed testDerivativePMap_dense))

/-- `H¹(0,∞)`: vectors with one square-integrable distributional derivative. -/
def sobolevH1 : Submodule ℂ HalfLineL2 := maximalDerivative.domain

/-- `H¹_0(0,∞)`: the closure of `C_c^∞(0,∞)` in the first-derivative graph norm.
The graph-closure definition incorporates the Dirichlet endpoint condition. -/
def sobolevH10 : Submodule ℂ HalfLineL2 := dirichletDerivative.domain

/-- `H²(0,∞)`: vectors with two square-integrable weak derivatives. -/
def sobolevH2 : Submodule ℂ HalfLineL2 :=
  (pmapMul maximalDerivative maximalDerivative).domain

/-- The zero-boundary Sobolev space is contained in the first Sobolev space. -/
theorem sobolevH10_le_H1 : sobolevH10 ≤ sobolevH1 :=
  dirichletDerivative_le_maximal.1

/-- A precise graph-closure characterization of `H¹_0`, with both function
and first derivative convergence in the actual `L²` norm. -/
theorem mem_sobolevH10_iff (u : HalfLineL2) :
    u ∈ sobolevH10 ↔ ∃ (φ : ℕ → HalfLineTest) (g : HalfLineL2),
      Tendsto (fun n => testToL2 (φ n)) atTop (𝓝 u) ∧
      Tendsto (fun n => testToL2 (testDerivative (φ n))) atTop (𝓝 g) := by
  rw [sobolevH10, dirichletDerivative,
    mem_domain_closure_iff testDerivativePMap_closable]
  constructor
  · rintro ⟨χ,g,hχ,hDχ⟩
    choose φ hφ using fun n => (χ n).2
    refine ⟨φ,g, ?_, ?_⟩
    · simpa only [hφ] using hχ
    · convert hDχ using 1
      funext n
      have he : χ n = ⟨testToL2 (φ n), testToL2_mem_testDerivative_domain (φ n)⟩ :=
        Subtype.ext (hφ n).symm
      rw [he, testDerivativePMap_apply]
  · rintro ⟨φ,g,hφ,hDφ⟩
    refine ⟨fun n => ⟨testToL2 (φ n), testToL2_mem_testDerivative_domain (φ n)⟩,
      g,hφ, ?_⟩
    simpa only [testDerivativePMap_apply] using hDφ

/-- The weak derivative tested against smooth functions in the half-line.
This is the conjugate of the usual distribution pairing
`∫ u φ' = -∫ g φ`, so complex-valued test functions introduce no restriction. -/
def HasWeakDerivative (u g : HalfLineL2) : Prop :=
  ∀ φ : HalfLineTest,
    ⟪u, testToL2 (testDerivative φ)⟫_ℂ = -⟪g, testToL2 φ⟫_ℂ

/-- The maximal derivative is genuinely the distributional derivative, not
an unrelated partial map: it has exactly the weak pairing on all test functions. -/
theorem maximalDerivative_hasWeakDerivative (u : maximalDerivative.domain) :
    HasWeakDerivative u (maximalDerivative u) := by
  intro φ
  have hu : (u : HalfLineL2) ∈ testDerivativePMap†.domain := by
    have h : (u : HalfLineL2) ∈ dirichletDerivative†.domain := u.2
    rwa [dirichletDerivative_adjoint_eq] at h
  have h := (LinearPMap.adjoint_isFormalAdjoint testDerivativePMap_dense
    ⟨u,hu⟩ ⟨testToL2 φ,testToL2_mem_testDerivative_domain φ⟩).symm
  rw [testDerivativePMap_apply] at h
  have he : maximalDerivative u = -testDerivativePMap† ⟨u,hu⟩ :=
    (LinearPMap.ext_iff.mp maximalDerivative_eq).2 (x := u) (hf := u.2) (hg := hu)
  rw [he]
  simpa only [inner_neg_left, neg_neg] using h

/-- The free Dirichlet Laplacian, concretely constructed from the closed
ordinary derivative as `D†D`. -/
def dirichletLaplacian : HalfLineL2 →ₗ.[ℂ] HalfLineL2 :=
  adjointMulSelf dirichletDerivative

/-- The domain is precisely `H²(0,∞) ∩ H¹_0(0,∞)`. -/
theorem mem_dirichletLaplacian_domain_iff (u : HalfLineL2) :
    u ∈ dirichletLaplacian.domain ↔ u ∈ sobolevH10 ∧ u ∈ sobolevH2 := by
  change u ∈ (pmapMul (dirichletDerivative†) dirichletDerivative).domain ↔ _
  rw [mem_domain_pmapMul_iff]
  constructor
  · rintro ⟨hD, hD'⟩
    refine ⟨hD, (mem_domain_pmapMul_iff maximalDerivative maximalDerivative u).mpr
      ⟨dirichletDerivative_le_maximal.1 hD, ?_⟩⟩
    change maximalDerivative ⟨u,dirichletDerivative_le_maximal.1 hD⟩ ∈
      dirichletDerivative†.domain
    rw [← dirichletDerivative_le_maximal.2 (x := ⟨u,hD⟩)
      (y := ⟨u,dirichletDerivative_le_maximal.1 hD⟩) rfl]
    exact hD'
  · rintro ⟨hD,hH2⟩
    obtain ⟨hM,hM'⟩ := (mem_domain_pmapMul_iff maximalDerivative maximalDerivative u).mp hH2
    refine ⟨hD, ?_⟩
    rw [dirichletDerivative_le_maximal.2 (x := ⟨u,hD⟩) (y := ⟨u,hM⟩) rfl]
    exact hM'

/-- The concrete free Dirichlet Laplacian is positive and self-adjoint. -/
theorem dirichletLaplacian_selfAdjoint_positive :
    IsSelfAdjoint dirichletLaplacian ∧ HasDenseDomain dirichletLaplacian ∧
      IsPositive dirichletLaplacian :=
  isSelfAdjoint_adjointMulSelf dirichletDerivative_dense dirichletDerivative_isClosed

/-- The Dirichlet Hamiltonian with an actual bounded real potential multiplier. -/
def dirichletSchrodinger (V : BoundedRealPotential) : HalfLineL2 →ₗ.[ℂ] HalfLineL2 :=
  dirichletLaplacian + (V.operator : HalfLineL2 →ₗ[ℂ] HalfLineL2).toPMap ⊤

/-- Bounded real potentials preserve self-adjointness on the true differential domain. -/
theorem dirichletSchrodinger_isSelfAdjoint (V : BoundedRealPotential) :
    IsSelfAdjoint (dirichletSchrodinger V) :=
  isSelfAdjoint_add_of_isSelfAdjoint dirichletLaplacian_selfAdjoint_positive.1
    V.operator_isSelfAdjoint

/-- The bounded potential leaves the exact Sobolev operator domain unchanged. -/
theorem mem_dirichletSchrodinger_domain_iff (V : BoundedRealPotential) (u : HalfLineL2) :
    u ∈ (dirichletSchrodinger V).domain ↔ u ∈ sobolevH10 ∧ u ∈ sobolevH2 := by
  change u ∈ dirichletLaplacian.domain ⊓ ⊤ ↔ _
  rw [inf_top_eq, mem_dirichletLaplacian_domain_iff]

/-- The Dirichlet Schrödinger form on the zero-boundary first Sobolev space. -/
def dirichletForm (V : BoundedRealPotential) (u : sobolevH10) : ℝ :=
  ‖dirichletDerivative u‖^2 + (⟪(u : HalfLineL2), V.operator u⟫_ℂ).re

/-- Nonnegative potentials dominate the free kinetic form on every vector in
the actual Dirichlet form domain, giving the source constants `ε=1`, `c=0`. -/
theorem dirichletForm_dominates_free (V : BoundedRealPotential)
    (hV : ∀ x, 0 < x → 0 ≤ V x) (u : sobolevH10) :
    ‖dirichletDerivative u‖^2 ≤ dirichletForm V u :=
  le_add_of_nonneg_right (V.inner_operator_re_nonneg hV u)

end ACInstability.Continuum
