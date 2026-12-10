module

public import ACInstability.Background.ContinuumCell
public import ACInstability.Transfers.Gap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! The actual continuum phase correction. The branch is fixed by the
positive real coefficient near lambda=0; all compact smoothness constants
are proved, and the trace formula is for the genuine ODE period. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix Matrix.Norms.L2Operator NNReal
open Set
open ACInstability.Background

namespace ACInstability.Transfer

@[expose] def continuumRealPart (p : ℝ×ℝ) : ℝ :=
  ((continuumBarrierFactor p.1 p.2 1) 0 0+(continuumBarrierFactor p.1 p.2 1) 1 1)/2

@[expose] def continuumImagPart (p : ℝ×ℝ) : ℝ :=
  ((continuumBarrierFactor p.1 p.2 1) 1 0-(continuumBarrierFactor p.1 p.2 1) 0 1)/2

@[expose] def continuumBeta (p : ℝ×ℝ) : ℝ :=
  Real.arctan (continuumImagPart p/continuumRealPart p)

@[expose] def continuumAmplitude (E l : ℝ) : ℝ :=
  Real.sqrt (continuumRealPart (E,l)^2+continuumImagPart (E,l)^2)

@[expose] def continuumEnergyPhase (E l : ℝ) (q : ℕ) : ℝ :=
  (q:ℝ)*Real.sqrt E+continuumBeta (E,l)

@[expose] def continuumPhaseDomain : Set (ℝ×ℝ) := {p | 0<p.1 ∧ p.2<p.1}

theorem continuumRealPart_formula (E l : ℝ) :
    continuumRealPart (E,l) = Real.cos (Real.sqrt (E-l))*Real.cos (Real.sqrt E)+
      ((Real.sqrt E/Real.sqrt (E-l)+Real.sqrt (E-l)/Real.sqrt E)/2)*
        Real.sin (Real.sqrt (E-l))*Real.sin (Real.sqrt E) := by
  simp [continuumRealPart, continuumBarrierFactor, normalizedContinuumConstant, rotation,
    Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
  ring

theorem continuumImagPart_formula (E l : ℝ) :
    continuumImagPart (E,l) =
      ((Real.sqrt E/Real.sqrt (E-l)+Real.sqrt (E-l)/Real.sqrt E)/2)*
        Real.sin (Real.sqrt (E-l))*Real.cos (Real.sqrt E)-
      Real.cos (Real.sqrt (E-l))*Real.sin (Real.sqrt E) := by
  simp [continuumImagPart, continuumBarrierFactor, normalizedContinuumConstant, rotation,
    Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
  ring

theorem continuumRealPart_contDiffOn : ContDiffOn ℝ 1 continuumRealPart continuumPhaseDomain := by
  have hE : ContDiffOn ℝ 1 (fun p : ℝ×ℝ => p.1) continuumPhaseDomain := by fun_prop
  have hl : ContDiffOn ℝ 1 (fun p : ℝ×ℝ => p.2) continuumPhaseDomain := by fun_prop
  have hk := hE.sqrt (fun p hp => hp.1.ne')
  have hh := (hE.sub hl).sqrt (fun p hp => (sub_pos.mpr hp.2).ne')
  have hk0 : ∀ p∈continuumPhaseDomain, Real.sqrt p.1≠0 :=
    fun p hp => (Real.sqrt_pos.mpr hp.1).ne'
  have hh0 : ∀ p∈continuumPhaseDomain, Real.sqrt (p.1-p.2)≠0 :=
    fun p hp => (Real.sqrt_pos.mpr (sub_pos.mpr hp.2)).ne'
  have hfactor := ((hk.div hh hh0).add (hh.div hk hk0)).div_const 2
  have hrep : continuumRealPart = fun p : ℝ×ℝ =>
      Real.cos (Real.sqrt (p.1-p.2))*Real.cos (Real.sqrt p.1)+
        ((Real.sqrt p.1/Real.sqrt (p.1-p.2)+Real.sqrt (p.1-p.2)/Real.sqrt p.1)/2)*
          Real.sin (Real.sqrt (p.1-p.2))*Real.sin (Real.sqrt p.1) := by
    funext p
    exact continuumRealPart_formula p.1 p.2
  rw [hrep]
  exact (hh.cos.mul hk.cos).add ((hfactor.mul hh.sin).mul hk.sin)

theorem continuumImagPart_contDiffOn : ContDiffOn ℝ 1 continuumImagPart continuumPhaseDomain := by
  have hE : ContDiffOn ℝ 1 (fun p : ℝ×ℝ => p.1) continuumPhaseDomain := by fun_prop
  have hl : ContDiffOn ℝ 1 (fun p : ℝ×ℝ => p.2) continuumPhaseDomain := by fun_prop
  have hk := hE.sqrt (fun p hp => hp.1.ne')
  have hh := (hE.sub hl).sqrt (fun p hp => (sub_pos.mpr hp.2).ne')
  have hk0 : ∀ p∈continuumPhaseDomain, Real.sqrt p.1≠0 :=
    fun p hp => (Real.sqrt_pos.mpr hp.1).ne'
  have hh0 : ∀ p∈continuumPhaseDomain, Real.sqrt (p.1-p.2)≠0 :=
    fun p hp => (Real.sqrt_pos.mpr (sub_pos.mpr hp.2)).ne'
  have hfactor := ((hk.div hh hh0).add (hh.div hk hk0)).div_const 2
  have hrep : continuumImagPart = fun p : ℝ×ℝ =>
      ((Real.sqrt p.1/Real.sqrt (p.1-p.2)+Real.sqrt (p.1-p.2)/Real.sqrt p.1)/2)*
        Real.sin (Real.sqrt (p.1-p.2))*Real.cos (Real.sqrt p.1)-
      Real.cos (Real.sqrt (p.1-p.2))*Real.sin (Real.sqrt p.1) := by
    funext p
    exact continuumImagPart_formula p.1 p.2
  rw [hrep]
  exact ((hfactor.mul hh.sin).mul hk.cos).sub (hh.cos.mul hk.sin)

theorem continuumRealPart_error (E l : ℝ) :
    |continuumRealPart (E,l)-1|≤‖continuumBarrierFactor E l 1-(1:Mat2)‖ := by
  let B := continuumBarrierFactor E l 1
  have h0 := abs_entry_le_norm (B-1) 0 0
  have h1 := abs_entry_le_norm (B-1) 1 1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h0 h1
  have hadd := abs_add_le (B 0 0-1) (B 1 1-1)
  have hshape : continuumRealPart (E,l)-1 = ((B 0 0-1)+(B 1 1-1))/2 := by
    dsimp [continuumRealPart,B]
    ring
  rw [hshape, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem continuum_phase_lipschitz_constants (a b : ℝ) (ha : 0<a) :
    ∃ l0 : ℝ, 0<l0 ∧ l0≤a/2 ∧ ∃ K B : ℝ≥0,
      (∀ E∈Icc a b, ∀ l∈Icc (0:ℝ) l0, 1/2<continuumRealPart (E,l)) ∧
      LipschitzOnWith K Real.sqrt (Icc a b) ∧
      LipschitzOnWith B continuumBeta ((Icc a b)×ˢ(Icc (0:ℝ) l0)) := by
  obtain ⟨C,hC,herr⟩ := continuumBarrierFactor_uniform_error a b ha
  let l0 := min (a/2) (1/(4*C))
  have hl0 : 0<l0 := lt_min (half_pos ha) (by positivity)
  have hbox : (Icc a b)×ˢ(Icc (0:ℝ) l0) ⊆ continuumPhaseDomain := by
    intro p hp
    have hsmall : p.2≤a/2 := hp.2.2.trans (min_le_left _ _)
    exact ⟨ha.trans_le hp.1.1, by linarith [hp.1.1]⟩
  have hreal (E : ℝ) (hE : E∈Icc a b) (l : ℝ) (hl : l∈Icc (0:ℝ) l0) :
      1/2<continuumRealPart (E,l) := by
    have hab := (continuumRealPart_error E l).trans
      (herr E hE l ⟨hl.1, hl.2.trans (min_le_left _ _)⟩ 1 ⟨by norm_num,le_rfl⟩)
    have hCl : C*l≤1/4 := by
      have h := mul_le_mul_of_nonneg_left (hl.2.trans (min_le_right _ _)) hC.le
      have hcancel : C*(1/(4*C))=1/4 := by field_simp [hC.ne']
      rwa [hcancel] at h
    linarith [(abs_le.mp hab).1]
  have hbeta : ContDiffOn ℝ 1 continuumBeta ((Icc a b)×ˢ(Icc (0:ℝ) l0)) :=
    (((continuumImagPart_contDiffOn.mono hbox).div
      (continuumRealPart_contDiffOn.mono hbox)
      (fun p hp => ne_of_gt (by linarith [hreal p.1 hp.1 p.2 hp.2]))).arctan)
  obtain ⟨B,hB⟩ := hbeta.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  have hsqrt : ContDiffOn ℝ 1 Real.sqrt (Icc a b) :=
    contDiffOn_id.sqrt (fun E hE => (ha.trans_le hE.1).ne')
  obtain ⟨K,hK⟩ := hsqrt.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  exact ⟨l0,hl0,min_le_left _ _,K,B,hreal,hK,hB⟩

theorem continuum_amplitude_pair_identity (x y t : ℝ) (hx : 0<x) :
    Real.sqrt (x^2+y^2)*Real.cos (t+Real.arctan (y/x)) = x*Real.cos t-y*Real.sin t := by
  have hs := Real.sq_sqrt (by positivity : 0≤x^2+y^2)
  have hr := Real.sq_sqrt (by positivity : 0≤1+(y/x)^2)
  have hratio : x^2*(1+(y/x)^2)=x^2+y^2 := by field_simp [hx.ne']
  have hshape : Real.sqrt (x^2+y^2)=x*Real.sqrt (1+(y/x)^2) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg (x^2+y^2))
      (mul_nonneg hx.le (Real.sqrt_nonneg (1+(y/x)^2)))).mp
    rw [mul_pow,hr,hratio,hs]
  rw [hshape,mul_assoc,phase_amplitude_identity]
  field_simp [hx.ne']

theorem continuumPeriod_phase_trace (E l : ℝ) (q : ℕ) (hE : 0<E) (hlE : l<E)
    (hreal : 0<continuumRealPart (E,l)) :
    Matrix.trace (continuumPeriod E l q)/2 =
      continuumAmplitude E l*Real.cos (continuumEnergyPhase E l q) := by
  have hnormalized : Matrix.trace (continuumConjugate E (continuumPeriod E l q)) =
      Matrix.trace (continuumPeriod E l q) := by
    unfold continuumConjugate
    rw [Matrix.trace_mul_comm,←mul_assoc,
      Matrix.mul_nonsing_inv _ (continuumBasis_isUnit_det E hE),one_mul]
  rw [←hnormalized,continuumPeriod_normalized E l q hE hlE]
  have htrace : Matrix.trace (continuumBarrierFactor E l 1*rotation (Real.sqrt E*(q:ℝ)))/2 =
      continuumRealPart (E,l)*Real.cos ((q:ℝ)*Real.sqrt E)-
        continuumImagPart (E,l)*Real.sin ((q:ℝ)*Real.sqrt E) := by
    simp [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,rotation,
      continuumRealPart,continuumImagPart,mul_comm]
    ring
  rw [htrace,←continuum_amplitude_pair_identity _ _ _ hreal]
  rfl

theorem continuumAmplitude_sq (E l : ℝ) (hE : 0<E) (hlE : l<E) :
    continuumAmplitude E l^2 =
      1+l^2*(Real.sin (Real.sqrt (E-l)))^2/(4*E*(E-l)) := by
  have hk : Real.sqrt E≠0 := (Real.sqrt_pos.mpr hE).ne'
  have hh : Real.sqrt (E-l)≠0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlE)).ne'
  have henergy : (Real.sqrt (E-l))^2=(Real.sqrt E)^2-l := by
    rw [Real.sq_sqrt hE.le,Real.sq_sqrt (sub_pos.mpr hlE).le]
  have hamp := ACInstability.continuum_amplitude_identity (Real.sqrt E) (Real.sqrt (E-l)) l hk hh henergy
  rw [Real.sq_sqrt hE.le,Real.sq_sqrt (sub_pos.mpr hlE).le] at hamp
  rw [continuumAmplitude,Real.sq_sqrt (by positivity),continuumRealPart_formula,continuumImagPart_formula]
  have htrig := Real.sin_sq_add_cos_sq (Real.sqrt E)
  calc
    _ = (Real.cos (Real.sqrt (E-l)))^2+
        ((Real.sqrt E/Real.sqrt (E-l)+Real.sqrt (E-l)/Real.sqrt E)/2)^2*
          (Real.sin (Real.sqrt (E-l)))^2 := by
      linear_combination ((Real.cos (Real.sqrt (E-l)))^2+
        (((Real.sqrt E/Real.sqrt (E-l)+Real.sqrt (E-l)/Real.sqrt E)/2)*
          Real.sin (Real.sqrt (E-l)))^2)*htrig
    _ = _ := hamp

theorem continuumWave_difference_lower {a b E F : ℝ} (ha : 0<a)
    (hE : E∈Icc a b) (hF : F∈Icc a b) (hEF : E≤F) :
    (F-E)/(2*Real.sqrt b) ≤ Real.sqrt F-Real.sqrt E := by
  have hEpos : 0<E := ha.trans_le hE.1
  have hFpos : 0<F := ha.trans_le hF.1
  have hb : 0<b := hEpos.trans_le hE.2
  have hmono : Real.sqrt E≤Real.sqrt F := Real.sqrt_le_sqrt hEF
  have hsum : Real.sqrt F+Real.sqrt E≤2*Real.sqrt b := by
    linarith [Real.sqrt_le_sqrt hF.2,Real.sqrt_le_sqrt hE.2]
  have hprod : (Real.sqrt F-Real.sqrt E)*(Real.sqrt F+Real.sqrt E)=F-E := by
    nlinarith [Real.sq_sqrt hEpos.le,Real.sq_sqrt hFpos.le]
  apply (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hb))).mpr
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hmono)]

/-- Positive signed separation, hence strict phase monotonicity once
q/(2 sqrt b) exceeds the compact beta Lipschitz constant. -/
theorem continuumEnergyPhase_difference_lower {a b E F l l0 : ℝ} (ha : 0<a)
    (hE : E∈Icc a b) (hF : F∈Icc a b) (hEF : E≤F)
    (hl : l∈Icc (0:ℝ) l0) (B : ℝ≥0)
    (hB : LipschitzOnWith B continuumBeta ((Icc a b)×ˢ(Icc (0:ℝ) l0))) (q : ℕ) :
    ((1/(2*Real.sqrt b))*(q:ℝ)-B)*(F-E) ≤
      continuumEnergyPhase F l q-continuumEnergyPhase E l q := by
  have hb := hB.dist_le_mul (x:=(F,l)) (y:=(E,l)) ⟨hF,hl⟩ ⟨hE,hl⟩
  simp only [Prod.dist_eq,dist_self,Real.dist_eq] at hb
  rw [max_eq_left (abs_nonneg (F-E)),abs_of_nonneg (sub_nonneg.mpr hEF)] at hb
  have hbeta := (abs_le.mp hb).1
  have hw := mul_le_mul_of_nonneg_left (continuumWave_difference_lower ha hE hF hEF)
    (Nat.cast_nonneg (α:=ℝ) q)
  have heq : (q:ℝ)*((F-E)/(2*Real.sqrt b))=(1/(2*Real.sqrt b))*(q:ℝ)*(F-E) := by ring
  rw [heq] at hw
  dsimp [continuumEnergyPhase]
  nlinarith

theorem continuumEnergyPhase_difference_upper {a b E F l l0 : ℝ}
    (hE : E∈Icc a b) (hF : F∈Icc a b) (hl : l∈Icc (0:ℝ) l0)
    (K B : ℝ≥0) (hK : LipschitzOnWith K Real.sqrt (Icc a b))
    (hB : LipschitzOnWith B continuumBeta ((Icc a b)×ˢ(Icc (0:ℝ) l0))) (q : ℕ) :
    |continuumEnergyPhase E l q-continuumEnergyPhase F l q| ≤
      ((q:ℝ)*K+B)*|E-F| := by
  have hk := hK.dist_le_mul E hE F hF
  have hb := hB.dist_le_mul (x:=(E,l)) (y:=(F,l)) ⟨hE,hl⟩ ⟨hF,hl⟩
  simp only [Prod.dist_eq,dist_self,Real.dist_eq] at hb
  rw [max_eq_left (abs_nonneg (E-F))] at hb
  simp only [Real.dist_eq] at hk
  have hsplit : continuumEnergyPhase E l q-continuumEnergyPhase F l q =
      (q:ℝ)*(Real.sqrt E-Real.sqrt F)+(continuumBeta (E,l)-continuumBeta (F,l)) := by
    dsimp [continuumEnergyPhase]
    ring
  rw [hsplit]
  have ht := abs_add_le ((q:ℝ)*(Real.sqrt E-Real.sqrt F))
    (continuumBeta (E,l)-continuumBeta (F,l))
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)] at ht
  have hw := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) q)
  nlinarith

end ACInstability.Transfer
