module
public import ACInstability.Essential.Spectrum
public import ACInstability.Essential.WeakLimits

/-! A genuine spectral point outside the singular-sequence essential
spectrum is an eigenvalue. The proof uses the actual bounded-inverse Weyl
criterion and density of Range(A-E) when Ker(A-E)=0, without a new spectrum
definition or an assumption of the desired eigenvalue conclusion. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Essential
open ACInstability.Continuum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem approximate_sequence_weaklyNull_of_no_eigen {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (E : ℝ)
    (hne : ∀ u : A.domain,A u=(E : ℂ) • (u : H) → (u : H)=0)
    (u : ℕ → A.domain) (hn : Tendsto (fun n => ‖(u n : H)‖) atTop (nhds 1))
    (he : Tendsto (fun n => ‖A (u n)-(E : ℂ) • (u n : H)‖) atTop (nhds 0)) :
    ∀ g : H,Tendsto (fun n => inner ℂ g (u n : H)) atTop (nhds 0) := by
  obtain ⟨C,hC⟩ := hn.bddAbove_range
  have hb (n : ℕ) : ‖(u n : H)‖≤C := hC (mem_range_self n)
  have hC0 : 0≤C := (norm_nonneg (u 0 : H)).trans (hb 0)
  apply tendsto_inner_zero_of_dense_core
    ((Continuum.range (subSmul A (E : ℂ)) : Submodule ℂ H) : Set H)
    (shifted_range_dense_of_no_eigen hA E hne) (fun n => (u n : H)) C hC0 hb
  intro g hg
  obtain ⟨v,hv⟩ := Continuum.mem_range.mp hg
  obtain rfl := hv
  have hsym : IsSymmetric A := (isSymmetric_iff_le_adjoint hA.dense_domain).mpr
    (LinearPMap.isSelfAdjoint_def.mp hA).ge
  have hvec : Tendsto (fun n => A (u n)-(E : ℂ) • (u n : H)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr he
  have hc : Continuous (fun x : H => inner ℂ (v : H) x) := continuous_const.inner continuous_id
  have hh := (hc.tendsto (0 : H)).comp hvec
  have heq (n : ℕ) :
      inner ℂ (A v-(E : ℂ) • (v : H)) (u n : H)=
        inner ℂ (v : H) (A (u n)-(E : ℂ) • (u n : H)) := by
    rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,hsym v (u n)]
  simpa only [Function.comp_def,subSmul_apply,heq,inner_zero_right] using hh

theorem mem_pointSpectrum_of_mem_pmapSpectrum_notMem_essSpectrum
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (E : ℝ)
    (hspec : (E : ℂ)∈pmapSpectrum A) (hne : E∉essSpectrum hA) :
    ∃ u : A.domain,(u : H)≠0 ∧ A u=(E : ℂ) • (u : H) := by
  by_contra hno
  have hzero (u : A.domain) (hu : A u=(E : ℂ) • (u : H)) : (u : H)=0 := by
    by_contra hne
    exact hno ⟨u,hne,hu⟩
  obtain ⟨u,hn,he⟩ := (mem_pmapSpectrum_iff_exists_weylSequence hA E).mp hspec
  exact hne ⟨u,hn,approximate_sequence_weaklyNull_of_no_eigen hA E hzero u hn he,he⟩

end ACInstability.Essential
