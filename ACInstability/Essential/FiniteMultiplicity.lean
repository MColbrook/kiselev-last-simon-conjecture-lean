module
public import ACInstability.Essential.Definitions
public import ACInstability.Continuum.UnboundedBasic
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Eigenspaces outside the genuine singular-sequence essential spectrum
are finite dimensional. An infinite Hilbert basis would itself provide a
singular Weyl sequence with residual identically zero. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Essential
open ACInstability.Continuum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem eigenKernel_isClosed {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ) :
    IsClosed ((Continuum.ker (subSmul A (E : ℂ)) : Submodule ℂ H) : Set H) := by
  have heq : ((Continuum.ker (subSmul A (E : ℂ)) : Submodule ℂ H) : Set H)=
      (fun u : H => (u,(E : ℂ) • u)) ⁻¹' (A.graph : Set (H×H)) := by
    ext u
    change u∈Continuum.ker (subSmul A (E : ℂ)) ↔ (u,(E : ℂ) • u)∈A.graph
    rw [Continuum.mem_ker,LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨hu,hzero⟩
      exact ⟨⟨u,hu⟩,rfl,sub_eq_zero.mp hzero⟩
    · rintro ⟨v,rfl,hv⟩
      exact ⟨v.2,sub_eq_zero.mpr hv⟩
  rw [heq]
  exact hA.isClosed.preimage (continuous_id.prodMk (continuous_const.smul continuous_id))

theorem eigenKernel_finiteDimensional_of_notMem_essSpectrum {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (E : ℝ) (hne : E∉essSpectrum hA) :
    FiniteDimensional ℂ (Continuum.ker (subSmul A (E : ℂ))) := by
  let K := Continuum.ker (subSmul A (E : ℂ))
  have hc : IsClosed (K : Set H) := eigenKernel_isClosed hA E
  letI : CompleteSpace K := hc.completeSpace_coe
  obtain ⟨w,b,hb⟩ := exists_hilbertBasis ℂ K
  by_cases hf : Finite w
  · letI := hf
    letI : Fintype w := Fintype.ofFinite w
    exact Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  · letI : Infinite w := not_finite_iff_infinite.mp hf
    let e : ℕ ↪ w := Infinite.natEmbedding w
    let φ (n : ℕ) : H := (b (e n) : K)
    have hmem (n : ℕ) : φ n∈A.domain :=
      (Continuum.mem_ker.mp (b (e n)).2).choose
    have hzero (n : ℕ) : A ⟨φ n,hmem n⟩-(E : ℂ) • φ n=0 :=
      (Continuum.mem_ker.mp (b (e n)).2).choose_spec
    have ho : Orthonormal ℂ φ := by
      rw [orthonormal_iff_ite]
      intro n m
      exact (orthonormal_iff_ite.mp (b.orthonormal.comp e e.injective)) n m
    apply False.elim
    apply hne
    apply mem_essSpectrum_of_orthonormal hA E (fun n => ⟨φ n,hmem n⟩) ho
    simp only [hzero,norm_zero]
    exact tendsto_const_nhds

end ACInstability.Essential
