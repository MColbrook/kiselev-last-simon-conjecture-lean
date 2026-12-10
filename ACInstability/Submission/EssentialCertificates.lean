module
public import ACInstability.Essential.Discrete
public import ACInstability.Essential.Weyl
public import ACInstability.Essential.Isolation
public import ACInstability.Submission.DiscreteGraph

/-! The standard singular Weyl-sequence definition expressed entirely using
the literal statement-side graph. These are exact two-way adapters; no new
essential-spectrum definition or spectral premise is added to the Challenge.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped InnerProductSpace BoundedContinuousFunction
namespace ACInstability.Submission
open ACInstability.Essential
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem bounded_singularSequence_iff_graph (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (G : H → H → Prop) (hG : ∀ u f, G u f ↔ A u=f) (E : ℝ) :
    E∈boundedEssSpectrum hA ↔
      ∃ u f : ℕ → H, (∀ n, G (u n) (f n)) ∧
        Tendsto (fun n => ‖u n‖) atTop (nhds 1) ∧
        (∀ g : H, Tendsto (fun n => inner ℂ g (u n)) atTop (nhds 0)) ∧
        Tendsto (fun n => ‖f n-(E : ℂ) • u n‖) atTop (nhds 0) := by
  constructor
  · rintro ⟨u,hn,hw,he⟩
    exact ⟨u,fun n => A (u n),fun n => (hG _ _).mpr rfl,hn,hw,he⟩
  · rintro ⟨u,f,hgraph,hn,hw,he⟩
    have heq (n : ℕ) : A (u n)=f n := (hG _ _).mp (hgraph n)
    refine ⟨u,hn,hw,?_⟩
    simpa only [heq] using he

theorem unbounded_singularSequence_iff_graph (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (G : H → H → Prop)
    (hG : ∀ u f, G u f ↔ ∃ hu : u∈A.domain, A ⟨u,hu⟩=f) (E : ℝ) :
    E∈essSpectrum hA ↔
      ∃ u f : ℕ → H, (∀ n, G (u n) (f n)) ∧
        Tendsto (fun n => ‖u n‖) atTop (nhds 1) ∧
        (∀ g : H, Tendsto (fun n => inner ℂ g (u n)) atTop (nhds 0)) ∧
        Tendsto (fun n => ‖f n-(E : ℂ) • u n‖) atTop (nhds 0) := by
  constructor
  · rintro ⟨u,hn,hw,he⟩
    exact ⟨fun n => (u n : H),fun n => A (u n),
      fun n => (hG _ _).mpr ⟨(u n).2,rfl⟩,hn,hw,he⟩
  · rintro ⟨u,f,hgraph,hn,hw,he⟩
    choose hd heq using fun n => (hG _ _).mp (hgraph n)
    refine ⟨fun n => ⟨u n,hd n⟩,hn,hw,?_⟩
    simpa only [heq] using he

theorem jacobiGraph_singularSequence_iff (v : ℕ →ᵇ ℝ)
    (hv : Tendsto (v : ℕ → ℝ) atTop (nhds 0)) (β : Option ℝ) (E : ℝ) :
    (∃ u f : ℕ → Palomar.LatticeSpace,
      (∀ n, Palomar.jacobiGraph (v : ℕ → ℝ) β (u n) (f n)) ∧
      Tendsto (fun n => ‖u n‖) atTop (nhds 1) ∧
      (∀ g : Palomar.LatticeSpace,
        Tendsto (fun n => inner ℂ g (u n)) atTop (nhds 0)) ∧
      Tendsto (fun n => ‖f n-(E : ℂ) • u n‖) atTop (nhds 0)) ↔
      E∈Icc (-2 : ℝ) 2 := by
  rw [← bounded_singularSequence_iff_graph
    (Discrete.boundaryJacobi v (Palomar.discreteBoundaryOfOption β))
    (Discrete.boundaryJacobi_selfAdjoint v (Palomar.discreteBoundaryOfOption β))
    (Palomar.jacobiGraph (v : ℕ → ℝ) β) (Palomar.jacobiGraph_actual v β) E]
  rw [Discrete.boundaryJacobi_essSpectrum_of_tendsto_zero v hv]

theorem isRealSpectralPoint_iff_pmapSpectrum (A : H →ₗ.[ℂ] H)
    (G : H → H → Prop)
    (hG : ∀ u f,G u f ↔ ∃ hu : u∈A.domain,A ⟨u,hu⟩=f) (E : ℝ) :
    Palomar.IsRealSpectralPoint G E ↔ (E : ℂ)∈Continuum.pmapSpectrum A := by
  unfold Palomar.IsRealSpectralPoint Continuum.pmapSpectrum Continuum.pmapResolventSet
  apply not_congr
  constructor
  · rintro ⟨R,hright,hleft⟩
    have hd (u : H) : R u∈A.domain := ((hG _ _).mp (hright u)).choose
    have ha (u : H) : A ⟨R u,hd u⟩=u+(E : ℂ) • R u :=
      ((hG _ _).mp (hright u)).choose_spec
    refine ⟨R,hd,?_,?_⟩
    · intro u
      rw [ha]
      abel
    · intro u
      exact hleft (u : H) (A u) ((hG _ _).mpr ⟨u.2,rfl⟩)
  · rintro ⟨R,hR⟩
    refine ⟨R,?_,?_⟩
    · intro u
      exact (hG _ _).mpr ⟨hR.mem_domain u,(sub_eq_iff_eq_add).mp (hR.rightInverse u)⟩
    · intro u f hg
      obtain ⟨hu,ha⟩ := (hG _ _).mp hg
      rw [← ha]
      exact hR.leftInverse ⟨u,hu⟩

theorem graph_eigenvectorSpan_eq_kernel (A : H →ₗ.[ℂ] H)
    (G : H → H → Prop)
    (hG : ∀ u f,G u f ↔ ∃ hu : u∈A.domain,A ⟨u,hu⟩=f) (E : ℝ) :
    Palomar.eigenvectorSpan G E=Continuum.ker (Continuum.subSmul A (E : ℂ)) := by
  have heq : {u : H | G u ((E : ℂ) • u)}=
      ((Continuum.ker (Continuum.subSmul A (E : ℂ)) : Submodule ℂ H) : Set H) := by
    ext u
    change G u ((E : ℂ) • u) ↔ u∈Continuum.ker (Continuum.subSmul A (E : ℂ))
    rw [hG,Continuum.mem_ker]
    simp only [Continuum.subSmul_apply,Continuum.subSmul_domain,sub_eq_zero]
  unfold Palomar.eigenvectorSpan
  rw [heq,Submodule.span_eq]

theorem discreteSpectrumOutside_of_ess_eq (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (G : H → H → Prop)
    (hG : ∀ u f,G u f ↔ ∃ hu : u∈A.domain,A ⟨u,hu⟩=f)
    (S : Set ℝ) (hS : IsClosed S) (heq : essSpectrum (A := A) hA=S) :
    Palomar.DiscreteSpectrumOutside G S := by
  intro E hE hs
  have hspec : (E : ℂ)∈Continuum.pmapSpectrum A :=
    (isRealSpectralPoint_iff_pmapSpectrum A G hG E).mp hs
  have hc : IsClosed (essSpectrum (A := A) hA) := by rw [heq];exact hS
  have hne : E∉essSpectrum (A := A) hA := by rw [heq];exact hE
  obtain ⟨⟨u,hu,huA⟩,hfinite,r,hr,hiso⟩ :=
    spectral_point_notMem_ess_isolated_finite_of_isClosed (A := A) hA hc E hspec hne
  refine ⟨⟨(u : H),hu,(hG _ _).mpr ⟨u.2,huA⟩⟩,?_,r,hr,?_⟩
  · rw [graph_eigenvectorSpan_eq_kernel A G hG E]
    exact hfinite
  · intro F hFE hFS
    exact hiso F hFE ((isRealSpectralPoint_iff_pmapSpectrum A G hG F).mp hFS)

end ACInstability.Submission
