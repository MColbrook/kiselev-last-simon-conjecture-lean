/-
Copyright (c) 2026 Matthew J. Colbrook.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Transfers.ExactComplexPhase
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Full joint smoothness, the literal source principal argument, and uniform
convergence of the complex amplitude. The regularity order is C-infinity,
not merely C1. Auxiliary proofs below work at every Mathlib regularity order.
The smoothness compositions generalize the existing project C1 proofs in
Background.ContinuumCell, Transfers.ContinuumPhase and PhaseDerivatives;
their formulas and domain restrictions are preserved.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Matrix Matrix.Norms.L2Operator ContDiff Topology NNReal
open ACInstability.Background
namespace ACInstability.Transfer

theorem normalizedContinuumConstant_contDiffOn_all (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun p : CellParameters => normalizedContinuumConstant p.1.1 p.1.2 p.2)
      cellParameterDomain := by
  have hE : ContDiffOn ℝ n (fun p : CellParameters => p.1.1) cellParameterDomain := by fun_prop
  have hl : ContDiffOn ℝ n (fun p : CellParameters => p.1.2) cellParameterDomain := by fun_prop
  have ht : ContDiffOn ℝ n (fun p : CellParameters => p.2) cellParameterDomain := by fun_prop
  have hk := hE.sqrt (fun p hp => hp.1.ne')
  have hh := (hE.sub hl).sqrt (fun p hp => (sub_pos.mpr hp.2).ne')
  have hk0 : ∀ p∈cellParameterDomain, Real.sqrt p.1.1≠0 :=
    fun p hp => (Real.sqrt_pos.mpr hp.1).ne'
  have hh0 : ∀ p∈cellParameterDomain, Real.sqrt (p.1.1-p.1.2)≠0 :=
    fun p hp => (Real.sqrt_pos.mpr (sub_pos.mpr hp.2)).ne'
  have hcos := (hh.mul ht).cos
  have hsin := (hh.mul ht).sin
  simp_rw [normalizedContinuumConstant_representation]
  exact (((hcos.smul_const (matrixUnit 0 0)).add
    ((((hk.div hh hh0).neg).mul hsin).smul_const (matrixUnit 0 1))).add
    (((hh.div hk hk0).mul hsin).smul_const (matrixUnit 1 0))).add
    (hcos.smul_const (matrixUnit 1 1))

theorem rotation_contDiffOn_all (n : WithTop ℕ∞) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} {g : X → ℝ}
    (hg : ContDiffOn ℝ n g s) : ContDiffOn ℝ n (fun x => rotation (g x)) s := by
  simp_rw [rotation_representation]
  exact (((hg.cos.smul_const (matrixUnit 0 0)).add
    (hg.sin.neg.smul_const (matrixUnit 0 1))).add
    (hg.sin.smul_const (matrixUnit 1 0))).add (hg.cos.smul_const (matrixUnit 1 1))

theorem continuumBarrierFactor_contDiffOn_all (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun p : CellParameters => continuumBarrierFactor p.1.1 p.1.2 p.2)
      cellParameterDomain := by
  have hE : ContDiffOn ℝ n (fun p : CellParameters => p.1.1) cellParameterDomain := by fun_prop
  have ht : ContDiffOn ℝ n (fun p : CellParameters => p.2) cellParameterDomain := by fun_prop
  have hk := hE.sqrt (fun p hp => hp.1.ne')
  exact (normalizedContinuumConstant_contDiffOn_all n).mul
    (rotation_contDiffOn_all n (hk.neg.mul ht))

def sourceBracket (p : CellParameters) : Mat2 :=
  let S := continuumBasis (Real.sqrt p.1.1)
  S⁻¹*ContinuumTransfer.constantTransfer p.1.2 p.1.1 p.2*
    ContinuumTransfer.constantTransfer 0 p.1.1 (-p.2)*S

theorem sourceBracket_eq_factor (p : CellParameters) (hp : p∈cellParameterDomain) :
    sourceBracket p=continuumBarrierFactor p.1.1 p.1.2 p.2 := by
  have h := continuumConjugate_mul p.1.1 hp.1
    (ContinuumTransfer.constantTransfer p.1.2 p.1.1 p.2)
    (ContinuumTransfer.constantTransfer 0 p.1.1 (-p.2))
  rw [continuumConstant_conjugacy p.1.1 p.1.2 p.2 hp.1 hp.2,
    continuumFree_conjugacy p.1.1 (-p.2) hp.1] at h
  simpa [sourceBracket,continuumConjugate,continuumBarrierFactor,mul_assoc,mul_neg,neg_mul] using h

theorem sourceBracket_contDiffOn : ContDiffOn ℝ ∞ sourceBracket cellParameterDomain := by
  exact (continuumBarrierFactor_contDiffOn_all ∞).congr
    (fun p hp => sourceBracket_eq_factor p hp)

theorem sourceBracket_zero (E t : ℝ) (hE : 0<E) : sourceBracket ((E,0),t)=1 := by
  rw [sourceBracket_eq_factor _ ⟨hE,hE⟩,continuumBarrierFactor_zero E t hE]

theorem continuumRealPart_contDiffOn_all (n : WithTop ℕ∞) :
    ContDiffOn ℝ n continuumRealPart continuumPhaseDomain := by
  have hE : ContDiffOn ℝ n (fun p : ℝ×ℝ => p.1) continuumPhaseDomain := by fun_prop
  have hl : ContDiffOn ℝ n (fun p : ℝ×ℝ => p.2) continuumPhaseDomain := by fun_prop
  have hk := hE.sqrt (fun p hp => hp.1.ne')
  have hh := (hE.sub hl).sqrt (fun p hp => (sub_pos.mpr hp.2).ne')
  have hk0 : ∀ p∈continuumPhaseDomain, Real.sqrt p.1≠0 :=
    fun p hp => (Real.sqrt_pos.mpr hp.1).ne'
  have hh0 : ∀ p∈continuumPhaseDomain, Real.sqrt (p.1-p.2)≠0 :=
    fun p hp => (Real.sqrt_pos.mpr (sub_pos.mpr hp.2)).ne'
  have hfactor := ((hk.div hh hh0).add (hh.div hk hk0)).div_const 2
  have hrep : continuumRealPart=fun p : ℝ×ℝ =>
      Real.cos (Real.sqrt (p.1-p.2))*Real.cos (Real.sqrt p.1)+
      ((Real.sqrt p.1/Real.sqrt (p.1-p.2)+Real.sqrt (p.1-p.2)/Real.sqrt p.1)/2)*
        Real.sin (Real.sqrt (p.1-p.2))*Real.sin (Real.sqrt p.1) := by
    funext p
    exact continuumRealPart_formula p.1 p.2
  rw [hrep]
  exact (hh.cos.mul hk.cos).add ((hfactor.mul hh.sin).mul hk.sin)

theorem continuumImagPart_contDiffOn_all (n : WithTop ℕ∞) :
    ContDiffOn ℝ n continuumImagPart continuumPhaseDomain := by
  have hE : ContDiffOn ℝ n (fun p : ℝ×ℝ => p.1) continuumPhaseDomain := by fun_prop
  have hl : ContDiffOn ℝ n (fun p : ℝ×ℝ => p.2) continuumPhaseDomain := by fun_prop
  have hk := hE.sqrt (fun p hp => hp.1.ne')
  have hh := (hE.sub hl).sqrt (fun p hp => (sub_pos.mpr hp.2).ne')
  have hk0 : ∀ p∈continuumPhaseDomain, Real.sqrt p.1≠0 :=
    fun p hp => (Real.sqrt_pos.mpr hp.1).ne'
  have hh0 : ∀ p∈continuumPhaseDomain, Real.sqrt (p.1-p.2)≠0 :=
    fun p hp => (Real.sqrt_pos.mpr (sub_pos.mpr hp.2)).ne'
  have hfactor := ((hk.div hh hh0).add (hh.div hk hk0)).div_const 2
  have hrep : continuumImagPart=fun p : ℝ×ℝ =>
      ((Real.sqrt p.1/Real.sqrt (p.1-p.2)+Real.sqrt (p.1-p.2)/Real.sqrt p.1)/2)*
        Real.sin (Real.sqrt (p.1-p.2))*Real.cos (Real.sqrt p.1)-
      Real.cos (Real.sqrt (p.1-p.2))*Real.sin (Real.sqrt p.1) := by
    funext p
    exact continuumImagPart_formula p.1 p.2
  rw [hrep]
  exact ((hfactor.mul hh.sin).mul hk.cos).sub (hh.cos.mul hk.sin)

theorem sourceZ_contDiffOn : ContDiffOn ℝ ∞ sourceZ continuumPhaseDomain := by
  have hR := Complex.ofRealCLM.contDiff.comp_contDiffOn (continuumRealPart_contDiffOn_all ∞)
  have hI := Complex.ofRealCLM.contDiff.comp_contDiffOn (continuumImagPart_contDiffOn_all ∞)
  have hrep : sourceZ=fun p => (continuumRealPart p:ℂ)+(continuumImagPart p:ℂ)*Complex.I := by
    funext p
    rcases p with ⟨E,l⟩
    apply Complex.ext <;> simp [sourceZ_re,sourceZ_im]
  rw [hrep]
  exact hR.add (hI.mul contDiffOn_const)

theorem sourceZ_uniform_error (a b : ℝ) (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∀ E∈Icc a b, ∀ l : ℝ, |l|≤a/2 → ‖sourceZ (E,l)-1‖≤C*|l| := by
  let s := Icc a b×ˢIcc (-a/2) (a/2)
  have hsub : s⊆continuumPhaseDomain := by
    intro p hp
    exact ⟨ha.trans_le hp.1.1,by linarith [hp.1.1,hp.2.2]⟩
  have hf : ContDiffOn ℝ 1 sourceZ s := (sourceZ_contDiffOn.of_le (by norm_num)).mono hsub
  obtain ⟨K,hK⟩ := hf.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  intro E hE l hl
  have hl' := abs_le.mp hl
  have h := hK.dist_le_mul (x:=(E,l)) (y:=(E,0)) ⟨hE,by constructor <;> linarith⟩
    ⟨hE,by constructor <;> linarith⟩
  rw [sourceZ_zero E (ha.trans_le hE.1),dist_eq_norm] at h
  simp only [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,max_eq_right (abs_nonneg l)] at h
  exact h.trans (by nlinarith [abs_nonneg l])

theorem sourceZ_tendsto_uniformly (a b : ℝ) (ha : 0<a) :
    ∀ e : ℝ, 0<e → ∃ d : ℝ, 0<d ∧ ∀ l : ℝ, |l|<d → ∀ E∈Icc a b,
      ‖sourceZ (E,l)-1‖<e := by
  obtain ⟨C,hC,hbound⟩ := sourceZ_uniform_error a b ha
  intro e he
  refine ⟨min (a/2) (e/C),lt_min (half_pos ha) (div_pos he hC),?_⟩
  intro l hl E hE
  have hsmall : |l|<e/C := hl.trans_le (min_le_right _ _)
  have hprod : C*|l|<e := by nlinarith [(lt_div_iff₀ hC).mp hsmall]
  exact (hbound E hE l (hl.le.trans (min_le_left _ _))).trans_lt hprod

theorem arg_eq_arctan_of_re_pos (z : ℂ) (hz : 0<z.re) :
    Complex.arg z=Real.arctan (z.im/z.re) := by
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [←Complex.tan_arg]
  exact (Real.arctan_tan harg.1 harg.2).symm

theorem continuumBeta_contDiffAt_all (n : WithTop ℕ∞) (E l : ℝ)
    (hE : 0<E) (hlE : l<E) (hreal : 0<continuumRealPart (E,l)) :
    ContDiffAt ℝ n continuumBeta (E,l) := by
  have hopen : IsOpen continuumPhaseDomain :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_fst)
  have hmem : (E,l)∈continuumPhaseDomain := ⟨hE,hlE⟩
  have hR := (continuumRealPart_contDiffOn_all n).contDiffAt (hopen.mem_nhds hmem)
  have hI := (continuumImagPart_contDiffOn_all n).contDiffAt (hopen.mem_nhds hmem)
  exact (Real.contDiff_arctan (n:=n)).contDiffAt.comp (E,l) (hI.div hR hreal.ne')

theorem sourceZ_arg_contDiffAt (E l : ℝ) (hE : 0<E) (hlE : l<E)
    (hreal : 0<continuumRealPart (E,l)) :
    ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => Complex.arg (sourceZ p)) (E,l) := by
  have hopen : IsOpen continuumPhaseDomain :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_fst)
  have hmem : (E,l)∈continuumPhaseDomain := ⟨hE,hlE⟩
  have hR := (continuumRealPart_contDiffOn_all ∞).contDiffAt (hopen.mem_nhds hmem)
  have hpos : ∀ᶠ p in 𝓝 (E,l), 0<continuumRealPart p :=
    hR.continuousAt.eventually (lt_mem_nhds hreal)
  have heq : (fun p => Complex.arg (sourceZ p)) =ᶠ[𝓝 (E,l)] continuumBeta := by
    filter_upwards [hpos] with p hp
    rcases p with ⟨F,v⟩
    rw [arg_eq_arctan_of_re_pos _ (by rw [sourceZ_re]; exact hp),sourceZ_im,sourceZ_re]
    rfl
  exact (continuumBeta_contDiffAt_all ∞ E l hE hlE hreal).congr_of_eventuallyEq heq

theorem sourceZ_principal_regularities (a b : ℝ) (ha : 0<a) :
    ∃ d : ℝ, 0<d ∧ ∀ E∈Icc a b, ∀ l : ℝ, |l|<d →
      0<(sourceZ (E,l)).re ∧
      Complex.arg (sourceZ (E,l))=Real.arctan ((sourceZ (E,l)).im/(sourceZ (E,l)).re) ∧
      ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => Complex.arg (sourceZ p)) (E,l) := by
  obtain ⟨d,hd,hbound⟩ := sourceZ_tendsto_uniformly a b ha (1/2) (by norm_num)
  refine ⟨min d (a/2),lt_min hd (half_pos ha),?_⟩
  intro E hE l hl
  have hsmall := hbound l (hl.trans_le (min_le_left _ _)) E hE
  have hre : |(sourceZ (E,l)).re-1|<1/2 := by
    have h := Complex.abs_re_le_norm (sourceZ (E,l)-1)
    simp only [Complex.sub_re,Complex.one_re] at h
    exact h.trans_lt hsmall
  have hpos : 0<(sourceZ (E,l)).re := by linarith [(abs_lt.mp hre).1]
  refine ⟨hpos,arg_eq_arctan_of_re_pos _ hpos,?_⟩
  apply sourceZ_arg_contDiffAt E l (ha.trans_le hE.1) _ (by rwa [←sourceZ_re])
  have hs : l<a/2 := (le_abs_self l).trans_lt (hl.trans_le (min_le_right _ _))
  linarith [hE.1]

theorem discreteBeta_contDiffOn_all :
    ContDiffOn ℝ ∞ discreteBeta {p : ℝ×ℝ | p.1∈Ioo (-2:ℝ) 2} := by
  intro p hp
  have hw : ContDiffAt ℝ ∞ (fun p : ℝ×ℝ => discreteWave p.1) p :=
    (Real.contDiffAt_arccos (by linarith [hp.1]) (by linarith [hp.2])).comp p
      (contDiffAt_fst.div_const 2)
  have hs : 0<Real.sin (discreteWave p.1) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr (by linarith [hp.2]))
      (Real.arccos_lt_pi.mpr (by linarith [hp.1]))
  exact ((contDiffAt_snd.div (contDiffAt_const.mul hw.sin) (by positivity)).arctan).contDiffWithinAt

/-- The literal coefficient of lambda² in the squared amplitude. -/
def continuumAmplitudeCoefficient (p : ℝ×ℝ) : ℝ :=
  Real.sin (Real.sqrt (p.1-p.2))^2/(4*p.1*(p.1-p.2))

theorem continuumAmplitudeCoefficient_contDiffOn_all (n : WithTop ℕ∞) :
    ContDiffOn ℝ n continuumAmplitudeCoefficient continuumPhaseDomain := by
  have hE : ContDiffOn ℝ n (fun p : ℝ×ℝ => p.1) continuumPhaseDomain := by fun_prop
  have hl : ContDiffOn ℝ n (fun p : ℝ×ℝ => p.2) continuumPhaseDomain := by fun_prop
  have hd := hE.sub hl
  have hh := hd.sqrt (fun p hp => (sub_pos.mpr hp.2).ne')
  have hfour : ContDiffOn ℝ n (fun _ : ℝ×ℝ => (4:ℝ)) continuumPhaseDomain := contDiffOn_const
  have hden := (hfour.mul hE).mul hd
  exact (hh.sin.pow 2).div hden (fun p hp => by
    have hpos : 0<p.1-p.2 := sub_pos.mpr hp.2
    have hEpos : 0<p.1 := hp.1
    positivity)

theorem continuumAmplitudeCoefficient_compact_bounds (a b : ℝ) (ha : 0<a) :
    ∃ C B : ℝ≥0, ∀ E∈Icc a b, ∀ l∈Icc (0:ℝ) (a/2),
      0≤continuumAmplitudeCoefficient (E,l) ∧ continuumAmplitudeCoefficient (E,l)≤C ∧
      |energyPartial continuumAmplitudeCoefficient (E,l)|≤B := by
  let s := Icc a b×ˢIcc (0:ℝ) (a/2)
  have hs : IsCompact s := isCompact_Icc.prod isCompact_Icc
  have hopen : IsOpen continuumPhaseDomain :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_fst)
  have hsub : s⊆continuumPhaseDomain := by
    intro p hp
    exact ⟨ha.trans_le hp.1.1,by linarith [hp.1.1,hp.2.2]⟩
  have hd (p : ℝ×ℝ) (hp : p∈s) : ContDiffAt ℝ 1 continuumAmplitudeCoefficient p :=
    (continuumAmplitudeCoefficient_contDiffOn_all 1).contDiffAt (hopen.mem_nhds (hsub hp))
  obtain ⟨B,hB⟩ := compact_energyPartial_bound continuumAmplitudeCoefficient s hs hd
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn
    ((continuumAmplitudeCoefficient_contDiffOn_all 1).continuousOn.mono hsub)
  refine ⟨⟨|C|+1,by positivity⟩,B,?_⟩
  intro E hE l hl
  have hmem : (E,l)∈s := ⟨hE,hl⟩
  have hn := hC (E,l) hmem
  rw [Real.norm_eq_abs] at hn
  refine ⟨?_,?_,hB (E,l) hmem⟩
  · have hpos : 0<E-l := by linarith [hE.1,hl.2]
    have hEpos : 0<E := ha.trans_le hE.1
    dsimp [continuumAmplitudeCoefficient]
    positivity
  · change continuumAmplitudeCoefficient (E,l)≤|C|+1
    exact (le_abs_self _).trans (hn.trans (by linarith [le_abs_self C]))
end ACInstability.Transfer
