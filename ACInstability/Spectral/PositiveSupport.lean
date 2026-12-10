module
public import ACInstability.Spectral.BandProjection
public import ACInstability.Continuum.Forms
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The genuine spectral measure of a positive unbounded realization has
zero mass on negative energies. Positivity is applied to actual compact
spectral projections, whose membership in the operator domain was proved
from the resolvent. No spectral-support assumption is used. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Continuum.CayleyRealization
open TauCeti.BorelCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H→ₗ.[ℂ]H} (C : CayleyRealization A)

theorem negative_band_measure_zero
    (hpos : ∀ u : A.domain, 0≤(inner ℂ (u:H) (A u)).re)
    (R δ : ℝ) (hδ : 0<δ) (hδR : δ≤R) (f : H) :
    C.realPVM.diag f (Icc (-R) (-δ))=0 := by
  have hR : 0≤R := hδ.le.trans hδR
  let S : Set ℝ := Icc (-R) (-δ)
  have hS : MeasurableSet S := measurableSet_Icc
  have hSK : S⊆Icc (-R) R := by
    intro t ht
    exact ⟨ht.1,ht.2.trans (by linarith)⟩
  let Q : H→L[ℂ]H := C.realPVM.proj S hS
  let hp := isBddMeasurable_indicator (C.realCoordinate_measurable hS)
  let hd := C.bandSymbol_isBddMeasurable R hR
  have hQbc : Q=borelCalculus C.isStarNormal hp := rfl
  have hPQ : C.bandProjection R*Q=Q := by
    change C.realPVM.proj (Icc (-R) R) measurableSet_Icc*C.realPVM.proj S hS=_
    rw [C.realPVM.proj_inter]
    exact C.realPVM.proj_congr (inter_eq_right.mpr hSK) _ _
  have hPQf : C.bandProjection R (Q f)=Q f :=
    congrArg (fun T : H→L[ℂ]H => T f) hPQ
  have hmem : Q f∈A.domain := by
    rw [← hPQf]
    exact C.bandProjection_mem_domain R hR (Q f)
  have hAQ : A ⟨Q f,hmem⟩=C.bandOperator R hR (Q f) := by
    have hh := C.bandProjection_operator_action R hR (Q f)
    simpa only [hPQf] using hh
  have hQcomm : Q*C.bandOperator R hR=C.bandOperator R hR*Q := by
    rw [hQbc,bandOperator]
    exact borelCalculus_comm C.isStarNormal hp hd
  have hQidem : Q*Q=Q := C.realPVM.proj_idem S hS
  have hQBQ : Q*C.bandOperator R hR*Q=C.bandOperator R hR*Q := by
    rw [hQcomm,mul_assoc,hQidem]
  have hi : inner ℂ (Q f) (C.bandOperator R hR (Q f))=
      inner ℂ f ((C.bandOperator R hR*Q) f) := by
    have hsym : IsSelfAdjoint Q := C.realPVM.isSelfAdjoint_proj S hS
    have hs : inner ℂ (Q f) (C.bandOperator R hR (Q f))=
        inner ℂ f (Q (C.bandOperator R hR (Q f))) :=
      hsym.isSymmetric f (C.bandOperator R hR (Q f))
    rw [hs]
    change inner ℂ f ((Q*C.bandOperator R hR*Q) f)=_
    rw [hQBQ]
  have hBQ : C.bandOperator R hR*Q=borelCalculus C.isStarNormal (hd.mul hp) := by
    rw [bandOperator,hQbc,← borelCalculus_mul]
  have hpositive := hpos ⟨Q f,hmem⟩
  rw [hAQ,hi,hBQ,inner_borelCalculus_self] at hpositive
  let μ := diagMeasure C.isStarNormal f
  let T : Set (spectrum ℂ C.unitaryOperator) := C.realCoordinate ⁻¹' S
  have hT : MeasurableSet T := C.realCoordinate_measurable hS
  have hint := (hd.mul hp).integrable μ
  have hgint := (hp.const_smul (-δ:ℂ)).integrable μ
  have hreal : 0≤∫ w, (C.bandSymbol R w*T.indicator (fun _ => (1:ℂ)) w).re ∂μ := by
    dsimp only [T]
    have hre := integral_re hint
    simp only [RCLike.re_eq_complex_re] at hre
    rw [hre]
    exact hpositive
  have hbound : (∫ w, (C.bandSymbol R w*T.indicator (fun _ => (1:ℂ)) w).re ∂μ)≤
      ∫ w, ((-δ:ℂ)*T.indicator (fun _ => (1:ℂ)) w).re ∂μ := by
    apply integral_mono hint.re hgint.re
    intro w
    by_cases hw : w∈T
    · have hws : C.realCoordinate w∈S := hw
      have hw' : w∈C.realCoordinate ⁻¹' S := hw
      have hwk : w∈C.realCoordinate ⁻¹' Icc (-R) R := hSK hws
      simpa only [bandSymbol,indicator_of_mem hwk,indicator_of_mem hw',mul_one,
        RCLike.re_eq_complex_re,Complex.ofReal_re,Complex.neg_re] using hws.2
    · have hw' : w∉C.realCoordinate ⁻¹' S := hw
      simp [hw']
  have heval : (∫ w, ((-δ:ℂ)*T.indicator (fun _ => (1:ℂ)) w).re ∂μ)=
      -δ*(μ T).toReal := by
    dsimp only [T]
    have hre := integral_re hgint
    simp only [RCLike.re_eq_complex_re] at hre
    rw [hre,integral_const_mul,integral_indicator_const _ hT]
    simp [measureReal_def,T]
  rw [heval] at hbound
  have hz : (μ T).toReal=0 := by
    have hn := ENNReal.toReal_nonneg (a:=μ T)
    nlinarith
  have hzero : μ T=0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
  rw [C.realPVM_diag,Measure.map_apply C.realCoordinate_measurable hS]
  exact hzero

theorem negative_halfline_measure_zero
    (hpos : ∀ u : A.domain, 0≤(inner ℂ (u:H) (A u)).re) (f : H) :
    C.realPVM.diag f (Iio (0:ℝ))=0 := by
  apply measure_null_of_locally_null (Iio (0:ℝ))
  intro E hE
  have hEn : E<0 := hE
  let R := 1-E
  let δ := -E/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hδR : δ≤R := by dsimp [δ,R]; linarith
  refine ⟨Icc (-R) (-δ),?_,C.negative_band_measure_zero hpos R δ hδ hδR f⟩
  apply mem_nhdsWithin_of_mem_nhds
  apply Icc_mem_nhds <;> dsimp [R,δ] <;> linarith

end ACInstability.Continuum.CayleyRealization
