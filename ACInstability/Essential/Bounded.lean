module
public import ACInstability.Essential.Definitions

/-! Bounded-operator singular Weyl sequences are preserved by actual compact
perturbations. This is the bounded full-domain instance of the same standard
essential-spectrum definition as the unbounded Weyl port. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped InnerProductSpace
namespace ACInstability.Essential
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem boundedEssSpectrum_subset_of_isCompactOperator_sub
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hK : IsCompactOperator ((B-A : H →L[ℂ] H) : H → H)) :
    boundedEssSpectrum hA ⊆ boundedEssSpectrum hB := by
  intro E hE
  obtain ⟨ψ,hn,hw,he⟩ := hE
  obtain ⟨C,hC⟩ := hn.bddAbove_range
  have hb : ∀ n : ℕ, ‖ψ n‖≤C := fun n => hC (mem_range_self n)
  have hk := IsCompactOperator.tendsto_norm_apply_of_weaklyNull hK hb hw
  have ha0 : Tendsto (fun n => A (ψ n)-(E : ℂ) • ψ n) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr he
  have hk0 : Tendsto (fun n => (B-A) (ψ n)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hk
  have hsum := ha0.add hk0
  have hb0 : Tendsto (fun n => B (ψ n)-(E : ℂ) • ψ n) atTop (nhds 0) := by
    have hfun : (fun n => (A (ψ n)-(E : ℂ) • ψ n)+(B-A) (ψ n))=
        (fun n => B (ψ n)-(E : ℂ) • ψ n) := by
      funext n
      rw [ContinuousLinearMap.sub_apply]
      abel
    simpa only [hfun,zero_add] using hsum
  exact ⟨ψ,hn,hw,tendsto_zero_iff_norm_tendsto_zero.mp hb0⟩

theorem boundedEssSpectrum_eq_of_isCompactOperator_sub
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hK : IsCompactOperator ((B-A : H →L[ℂ] H) : H → H)) :
    boundedEssSpectrum hA=boundedEssSpectrum hB := by
  apply Set.Subset.antisymm
  · exact boundedEssSpectrum_subset_of_isCompactOperator_sub hA hB hK
  · apply boundedEssSpectrum_subset_of_isCompactOperator_sub hB hA
    have heq : A-B=-(B-A) := by abel
    rw [heq]
    exact hK.neg

theorem boundedEssSpectrum_subset_Icc_of_norm_le
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (C : ℝ) (hC : ‖A‖≤C) :
    boundedEssSpectrum hA ⊆ Icc (-C) C := by
  intro E hE
  obtain ⟨ψ,hn,_,he⟩ := hE
  have hle (n : ℕ) : (|E|-C)*‖ψ n‖≤‖A (ψ n)-(E : ℂ) • ψ n‖ := by
    have htri := norm_le_norm_add_norm_sub (A (ψ n)) ((E : ℂ) • ψ n)
    have hop : ‖A (ψ n)‖≤C*‖ψ n‖ :=
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs] at htri
    nlinarith
  have hlim : Tendsto (fun n => (|E|-C)*‖ψ n‖) atTop (nhds (|E|-C)) := by
    simpa only [mul_one] using hn.const_mul (|E|-C)
  have habs : |E|-C≤0 := le_of_tendsto_of_tendsto hlim he (Eventually.of_forall hle)
  exact abs_le.mp (by linarith : |E|≤C)

end ACInstability.Essential
