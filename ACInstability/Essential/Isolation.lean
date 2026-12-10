module
public import ACInstability.Essential.PointSpectrum
public import ACInstability.Essential.FiniteMultiplicity
public import ACInstability.Essential.Accumulation
public import Mathlib.Tactic.LinearCombination

/-! In a real open gap of the genuine essential spectrum, every spectral
point is an isolated eigenvalue of finite multiplicity. Distinct approaching
eigenvalues would give an orthonormal singular Weyl sequence at their limit.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Essential
open ACInstability.Continuum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem eigenvectors_inner_eq_zero_of_ne {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (E F : ℝ) (hne : E≠F) (u v : A.domain)
    (hu : A u=(E : ℂ) • (u : H)) (hv : A v=(F : ℂ) • (v : H)) :
    inner ℂ (u : H) (v : H)=0 := by
  have hs : IsSymmetric A := (isSymmetric_iff_le_adjoint hA.dense_domain).mpr
    (LinearPMap.isSelfAdjoint_def.mp hA).ge
  have hi := hs u v
  rw [hu,hv,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hi
  have hc : ((E : ℂ)-(F : ℂ))*inner ℂ (u : H) (v : H)=0 := by
    rw [sub_mul,hi,sub_self]
  have hcoeff : (E : ℂ)-(F : ℂ)≠0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne hne)
  exact (mul_eq_zero.mp hc).resolve_left hcoeff

theorem exists_isolating_radius_of_essential_gap {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (E δ : ℝ) (hδ : 0<δ)
    (hgap : ∀ t : ℝ,|t-E|<δ → t∉essSpectrum hA) :
    ∃ r : ℝ,0<r ∧ ∀ t : ℝ,|t-E|<r → (t : ℂ)∈pmapSpectrum A → t=E := by
  by_contra hno
  push Not at hno
  let S : Set ℝ := {t | (t : ℂ)∈pmapSpectrum A}
  have hacc : ∀ r : ℝ,0<r → ∃ t∈S,0 < |t-E| ∧ |t-E|<r := by
    intro r hr
    obtain ⟨t,ht,hs,hn⟩ := hno r hr
    exact ⟨t,hs,abs_pos.mpr (sub_ne_zero.mpr hn),ht⟩
  obtain ⟨t,htinj,ht,hlim⟩ := exists_injective_sequence_of_accumulation S E δ hδ hacc
  have hex (n : ℕ) : ∃ u : A.domain,(u : H)≠0 ∧ A u=(t n : ℂ) • (u : H) :=
    mem_pointSpectrum_of_mem_pmapSpectrum_notMem_essSpectrum hA (t n) (ht n).1
      (hgap (t n) (ht n).2)
  choose u hu0 huA using hex
  let φ (n : ℕ) : A.domain := (‖(u n : H)‖ : ℂ)⁻¹ • u n
  have hnorm (n : ℕ) : ‖(φ n : H)‖=1 := by
    change ‖(‖(u n : H)‖ : ℂ)⁻¹ • (u n : H)‖=1
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu0 n))
  have hφA (n : ℕ) : A (φ n)=(t n : ℂ) • (φ n : H) := by
    dsimp only [φ]
    rw [A.map_smul,huA n]
    exact smul_comm _ _ _
  have ho : Orthonormal ℂ (fun n => (φ n : H)) := by
    rw [orthonormal_iff_ite]
    intro m n
    by_cases hmn : m=n
    · subst n
      simp [inner_self_eq_norm_sq_to_K,hnorm]
    · rw [if_neg hmn]
      exact eigenvectors_inner_eq_zero_of_ne hA (t m) (t n)
        (fun h => hmn (htinj h)) (φ m) (φ n) (hφA m) (hφA n)
  have hre (n : ℕ) : ‖A (φ n)-(E : ℂ) • (φ n : H)‖=|t n-E| := by
    rw [hφA,← sub_smul,← Complex.ofReal_sub,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,hnorm,mul_one]
  have he : Tendsto (fun n => ‖A (φ n)-(E : ℂ) • (φ n : H)‖) atTop (nhds 0) := by
    simpa only [hre] using hlim
  have hE := mem_essSpectrum_of_orthonormal hA E φ ho he
  exact hgap E (by simpa only [sub_self,abs_zero] using hδ) hE

theorem spectral_point_in_essential_gap_isolated_finite {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (E δ : ℝ) (hδ : 0<δ)
    (hgap : ∀ t : ℝ,|t-E|<δ → t∉essSpectrum hA)
    (hspec : (E : ℂ)∈pmapSpectrum A) :
    (∃ u : A.domain,(u : H)≠0 ∧ A u=(E : ℂ) • (u : H)) ∧
      FiniteDimensional ℂ (Continuum.ker (subSmul A (E : ℂ))) ∧
      ∃ r : ℝ,0<r ∧ ∀ t : ℝ,|t-E|<r → (t : ℂ)∈pmapSpectrum A → t=E := by
  have hne := hgap E (by simpa only [sub_self,abs_zero] using hδ)
  exact ⟨mem_pointSpectrum_of_mem_pmapSpectrum_notMem_essSpectrum hA E hspec hne,
    eigenKernel_finiteDimensional_of_notMem_essSpectrum hA E hne,
    exists_isolating_radius_of_essential_gap hA E δ hδ hgap⟩

theorem spectral_point_notMem_ess_isolated_finite_of_isClosed {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hclosed : IsClosed (essSpectrum hA)) (E : ℝ)
    (hspec : (E : ℂ)∈pmapSpectrum A) (hne : E∉essSpectrum hA) :
    (∃ u : A.domain,(u : H)≠0 ∧ A u=(E : ℂ) • (u : H)) ∧
      FiniteDimensional ℂ (Continuum.ker (subSmul A (E : ℂ))) ∧
      ∃ r : ℝ,0<r ∧ ∀ t : ℝ,|t-E|<r → (t : ℂ)∈pmapSpectrum A → t=E := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl E hne
  apply spectral_point_in_essential_gap_isolated_finite hA E δ hδ _ hspec
  intro t ht
  apply hsub
  simpa only [Metric.mem_ball,Real.dist_eq] using ht

end ACInstability.Essential
