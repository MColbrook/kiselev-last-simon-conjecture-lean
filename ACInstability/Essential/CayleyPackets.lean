module
public import ACInstability.Essential.Definitions
public import ACInstability.Spectral.BandProjection
public import ACInstability.Spectral.MaximalMeasure

/-! Actual Weyl sequences from disjoint spectral windows. Every packet is
in the true unbounded operator domain, because compact spectral projections
map into that domain. No essential-spectrum assertion is a premise. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Continuum.CayleyRealization
open TauCeti.BorelCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H→ₗ.[ℂ]H} (C : CayleyRealization A)

theorem mem_essSpectrum_of_disjoint_windows (hA : IsSelfAdjoint A)
    (E R : ℝ) (hR : 0≤R) (S : ℕ→Set ℝ) (hS : ∀ n,MeasurableSet (S n))
    (hSK : ∀ n,S n⊆Icc (-R) R) (hdisj : Pairwise (fun m n => Disjoint (S m) (S n)))
    (u : H) (hmass : ∀ n,C.realPVM.diag u (S n)≠0)
    (d : ℕ→ℝ) (hd : ∀ n,0≤d n)
    (hclose : ∀ n,∀ t∈S n,|t-E|≤d n) (hlim : Tendsto d atTop (nhds 0)) :
    E∈Essential.essSpectrum hA := by
  let P (n : ℕ) := C.realPVM.proj (S n) (hS n)
  let q (n : ℕ) : H := P n u
  have hq (n : ℕ) : q n≠0 := by
    intro hzero
    exact hmass n ((Spectral.pvm_diag_null_iff_projection_zero C.realPVM u (S n) (hS n)).mpr hzero)
  let φ (n : ℕ) : H := ((‖q n‖:ℂ)⁻¹) • q n
  have hn (n : ℕ) : ‖φ n‖=1 := by
    dsimp only [φ]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hq n))
  have hPφ (n : ℕ) : P n (φ n)=φ n := by
    have hid := congrArg (fun T : H→L[ℂ]H => T u) (C.realPVM.proj_idem (S n) (hS n))
    change P n (q n)=q n at hid
    simp only [φ,map_smul,hid]
  have hBP (n : ℕ) : C.bandProjection R*P n=P n := by
    change C.realPVM.proj (Icc (-R) R) measurableSet_Icc*C.realPVM.proj (S n) (hS n)=_
    rw [C.realPVM.proj_inter]
    exact C.realPVM.proj_congr (inter_eq_right.mpr (hSK n)) _ _
  have hBφ (n : ℕ) : C.bandProjection R (φ n)=φ n := by
    have hp := congrArg (fun T : H→L[ℂ]H => T u) (hBP n)
    change C.bandProjection R (q n)=q n at hp
    simp only [φ,map_smul,hp]
  have hmem (n : ℕ) : φ n∈A.domain := by
    rw [← hBφ n]
    exact C.bandProjection_mem_domain R hR (φ n)
  have hortho : Orthonormal ℂ φ := by
    rw [orthonormal_iff_ite]
    intro m n
    by_cases hmn : m=n
    · subst n
      simp [inner_self_eq_norm_sq_to_K,hn]
    · have hPP : P m*P n=0 := by
        change C.realPVM.proj (S m) (hS m)*C.realPVM.proj (S n) (hS n)=0
        rw [C.realPVM.proj_inter]
        rw [C.realPVM.proj_congr (Set.disjoint_iff_inter_eq_empty.mp (hdisj hmn)) _
          MeasurableSet.empty,C.realPVM.proj_empty]
      have hqi : inner ℂ (q m) (q n)=0 := by
        have hs : inner ℂ (P m u) (P n u)=inner ℂ u (P m (P n u)) :=
          (C.realPVM.isSelfAdjoint_proj (S m) (hS m)).isSymmetric u (P n u)
        rw [hs,← mul_apply_eq_comp,hPP,zero_apply,inner_zero_right]
      simp [φ,inner_smul_left,inner_smul_right,hqi,hmn]
  have hest (n : ℕ) : ‖A ⟨φ n,hmem n⟩-(E:ℂ) • φ n‖≤d n := by
    let hp := isBddMeasurable_indicator (C.realCoordinate_measurable (hS n))
    let h1 := IsBddMeasurable.of_continuous (1 : C(spectrum ℂ C.unitaryOperator,ℂ))
    let hb := (C.bandSymbol_isBddMeasurable R hR).add (h1.const_smul (-E:ℂ))
    let hf := hb.mul hp
    have hbound (w : spectrum ℂ C.unitaryOperator) :
        ‖(C.bandSymbol R w+(-E:ℂ)*1)*
          (C.realCoordinate ⁻¹' S n).indicator (fun _ => (1:ℂ)) w‖≤d n := by
      by_cases hw : w∈C.realCoordinate ⁻¹' S n
      · have hwk : w∈C.realCoordinate ⁻¹' Icc (-R) R := hSK n hw
        simp only [bandSymbol,indicator_of_mem hwk,indicator_of_mem hw,mul_one]
        change ‖((C.realCoordinate w:ℂ)-(E:ℂ))‖≤d n
        rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
        exact hclose n _ hw
      · simp [hw,hd n]
    have hcalc : borelCalculus C.isStarNormal hf=
        (C.bandOperator R hR-(E:ℂ) • (1 : H→L[ℂ]H))*P n := by
      rw [borelCalculus_mul C.isStarNormal hb hp,
        borelCalculus_add C.isStarNormal (C.bandSymbol_isBddMeasurable R hR)
          (h1.const_smul (-E:ℂ)),
        borelCalculus_const_smul C.isStarNormal (-E:ℂ) h1,
        borelCalculus_one C.isStarNormal h1]
      simp only [bandOperator,neg_smul,sub_eq_add_neg]
      rfl
    have hAφ : A ⟨φ n,hmem n⟩=C.bandOperator R hR (φ n) := by
      have hh := C.bandProjection_operator_action R hR (φ n)
      simpa only [hBφ n] using hh
    have hh := norm_borelCalculus_apply_le C.isStarNormal hf (hd n) hbound (φ n)
    rw [hcalc,mul_apply_eq_comp,hPφ,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,one_apply_eq_self,hn,mul_one,← hAφ] at hh
    exact hh
  apply Essential.mem_essSpectrum_of_orthonormal hA E (fun n => ⟨φ n,hmem n⟩) hortho
  exact squeeze_zero (fun n => norm_nonneg _) hest hlim
end ACInstability.Continuum.CayleyRealization

namespace ACInstability.Essential
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem essSpectrum_nonnegative_of_inner {A : H→ₗ.[ℂ]H} (hA : IsSelfAdjoint A)
    (hpos : ∀ u : A.domain,0≤(inner ℂ (u:H) (A u)).re) :
    essSpectrum hA⊆Ici (0:ℝ) := by
  intro E hE
  obtain ⟨ψ,hn,_,he⟩ := hE
  have hre (u : H) : (inner ℂ u u).re=‖u‖^2 := by
    simpa only [RCLike.re_eq_complex_re] using (norm_sq_eq_re_inner (𝕜:=ℂ) u).symm
  have hle (n : ℕ) : -E*‖(ψ n:H)‖^2≤
      ‖(ψ n:H)‖*‖A (ψ n)-(E:ℂ) • (ψ n:H)‖ := by
    have hp := hpos (ψ n)
    have hh := (Complex.re_le_norm (inner ℂ (ψ n:H)
      (A (ψ n)-(E:ℂ) • (ψ n:H)))).trans
      (norm_inner_le_norm (ψ n:H) (A (ψ n)-(E:ℂ) • (ψ n:H)))
    rw [inner_sub_right,inner_smul_right,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hre] at hh
    linarith
  have hl : Tendsto (fun n => -E*‖(ψ n:H)‖^2) atTop (nhds (-E)) := by
    simpa only [one_pow,mul_one] using (hn.pow 2).const_mul (-E)
  have hr : Tendsto (fun n => ‖(ψ n:H)‖*‖A (ψ n)-(E:ℂ) • (ψ n:H)‖)
      atTop (nhds 0) := by simpa only [one_mul,mul_zero] using hn.mul he
  have hh := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall hle)
  change 0≤E
  linarith
end ACInstability.Essential
