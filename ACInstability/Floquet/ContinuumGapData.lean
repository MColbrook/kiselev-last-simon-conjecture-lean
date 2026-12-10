module
public import ACInstability.Floquet.UniformGapAux
public import ACInstability.Floquet.GapData

/-! Uniform gap data for genuine continuum one-barrier periods, on arbitrary
compact positive-energy intervals separated from the free resonances. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology NNReal Matrix Matrix.Norms.L2Operator
namespace ACInstability.Floquet
open Transfer Background

theorem continuum_uniform_gap_data_of_sine_bound (a b sigma : ℝ)
    (ha : 0<a) (hab : a≤b) (hsigma : 0<sigma)
    (hsine : ∀ E∈Icc a b, sigma≤|Real.sin (Real.sqrt E)|) :
    ∃ delta : ℝ, 0<delta ∧ ∃ Q : ℕ, 2≤Q ∧ ∃ c C w B K : ℝ,
      0<c ∧ 0<C ∧ 0<w ∧ 0<B ∧ 0<K ∧
      ∀ l∈Ioo (0:ℝ) delta, ∀ q : ℕ, Q≤q →
        QuantitativeGapData a b (c*(q:ℝ)) (C*(q:ℝ)) (w*l) (K*l) (B*l^2)
          (fun E => continuumAmplitude E l) (fun E => continuumEnergyPhase E l q)
          (fun E => continuumPeriod E l q) := by
  have hb : 0<b := ha.trans_le hab
  obtain ⟨d,hd,hdhalf,Kw,Bp,hreal,hKw,hBp⟩ := continuum_phase_lipschitz_constants a b ha
  obtain ⟨Ca,Da,hCa⟩ := continuumAmplitudeCoefficient_compact_bounds a b ha
  obtain ⟨Ka,hKa⟩ := continuumCoefficient_compact_lipschitz a b ha
  let c : ℝ := 1/(4*Real.sqrt b)
  let w : ℝ := sigma/(8*b)
  let upper := Real.sqrt (Ca:ℝ)+1
  have hc : 0<c := by dsimp [c]; positivity
  have hw : 0<w := by dsimp [w]; positivity
  have hupper : 0<upper := by dsimp [upper]; positivity
  have hupperSq : (Ca:ℝ)≤upper^2 := by
    dsimp [upper]
    nlinarith [Real.sq_sqrt Ca.coe_nonneg,Real.sqrt_nonneg (Ca:ℝ)]
  let dbase := min d (sigma*Real.sqrt a/2)
  have hdbase : 0<dbase := lt_min hd (by positivity)
  obtain ⟨Q0,hQ0⟩ := exists_nat_ge (4*(Bp:ℝ)*Real.sqrt b+2)
  let Q := max Q0 2
  obtain ⟨delta,hdelta,hdeltaBase,hsmall⟩ := small_gap_parameters dbase c w ((Ka:ℝ)+1)
    hdbase hc hw (by positivity)
  refine ⟨delta,hdelta,Q,Nat.le_max_right _ _,c,(Kw:ℝ)+Bp+1,w,(Ka:ℝ)+1,upper,
    hc,by positivity,hw,by positivity,hupper,?_⟩
  intro l hl q hq
  have hq2 : 2≤q := (Nat.le_max_right _ _).trans hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hqpos : (0:ℝ)<q := by linarith
  have hlpos : 0<l := hl.1
  have hld : l≤d := hl.2.le.trans (hdeltaBase.trans (min_le_left _ _))
  have hlhalf : l≤a/2 := hld.trans hdhalf
  have hlsine : l≤sigma*Real.sqrt a/2 :=
    hl.2.le.trans (hdeltaBase.trans (min_le_right _ _))
  have hlbox : l∈Icc (0:ℝ) d := ⟨hlpos.le,hld⟩
  have hlA : l∈Icc (0:ℝ) (a/2) := ⟨hlpos.le,hlhalf⟩
  have hEl (E : ℝ) (hE : E∈Icc a b) : l<E := by linarith [hE.1]
  have hq0 : (Q0:ℝ)≤q := by exact_mod_cast (le_max_left Q0 2).trans hq
  have hBpSmall : (Bp:ℝ)≤(q:ℝ)/(4*Real.sqrt b) := by
    apply (le_div_iff₀ (by positivity : 0<4*Real.sqrt b)).mpr
    nlinarith
  have hsmall' := hsmall l hl q hq2
  have hwaveC : ContinuousOn Real.sqrt (Icc a b) := hKw.continuousOn
  have hbetaC : ContinuousOn (fun E : ℝ => continuumBeta (E,l)) (Icc a b) :=
    hBp.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun E hE => ⟨hE,hlbox⟩)
  refine {
    c_pos := mul_pos hc hqpos
    C_pos := by positivity
    r_pos := mul_pos hw hlpos
    s_pos := mul_pos hupper hlpos
    L_nonneg := by positivity
    r_le_half := hsmall'.1
    lip_le := hsmall'.2
    phase_cont := ?_
    phase_bounds := ?_
    amp_one_le := fun E hE => continuumAmplitude_one_le E l (ha.trans_le hE.1) (hEl E hE)
    amp_sq_lower := ?_
    amp_sq_upper := ?_
    amp_lipschitz := ?_
    halftrace := ?_
    det_one := ?_ }
  · change ContinuousOn (fun E => (q:ℝ)*Real.sqrt E+continuumBeta (E,l)) (Icc a b)
    exact (hwaveC.const_mul (q:ℝ)).add hbetaC
  · intro x hx y hy hxy
    have hlo := continuumEnergyPhase_difference_lower ha hx hy hxy hlbox Bp hBp q
    have hup := continuumEnergyPhase_difference_upper hx hy hlbox Kw Bp hKw hBp q
    have hdxy : |x-y|=y-x := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
    rw [hdxy] at hup
    have hlowRate : c*(q:ℝ)≤(1/(2*Real.sqrt b))*(q:ℝ)-Bp := by
      dsimp [c]
      have heq : (1/(4*Real.sqrt b))*(q:ℝ)=(q:ℝ)/(4*Real.sqrt b) := by ring
      have heq' : (1/(2*Real.sqrt b))*(q:ℝ)=2*((q:ℝ)/(4*Real.sqrt b)) := by ring
      rw [heq,heq']
      linarith
    have hlow := mul_le_mul_of_nonneg_right hlowRate (sub_nonneg.mpr hxy)
    have hrate : (q:ℝ)*Kw+Bp≤((Kw:ℝ)+Bp+1)*(q:ℝ) := by
      nlinarith [Bp.coe_nonneg]
    have huprate := mul_le_mul_of_nonneg_right hrate (sub_nonneg.mpr hxy)
    have hup' : |continuumEnergyPhase y l q-continuumEnergyPhase x l q|≤
        ((q:ℝ)*Kw+Bp)*(y-x) := by simpa only [abs_sub_comm] using hup
    have hplain := (le_abs_self (continuumEnergyPhase y l q-continuumEnergyPhase x l q)).trans hup'
    constructor
    · exact hlow.trans hlo
    · linarith [hplain.trans huprate]
  · intro E hE
    have h := continuumAmplitude_uniform_lower ha hE hlpos.le hlhalf hsigma (hsine E hE) hlsine
    have heq : 4*(w*l)^2=sigma^2*l^2/(16*b^2) := by
      dsimp [w]
      field_simp [hb.ne']
      ring
    rwa [heq]
  · intro E hE
    rw [continuumAmplitude_sq_coefficient E l (ha.trans_le hE.1) (hEl E hE)]
    have h := mul_le_mul_of_nonneg_left ((hCa E hE l hlA).2.1.trans hupperSq) (sq_nonneg l)
    nlinarith
  · intro x hx y hy
    have h := amplitude_difference_of_squared_coefficient (fun E => continuumAmplitude E l)
      (fun E => continuumAmplitudeCoefficient (E,l)) l (Ka:ℝ) x y
      (continuumAmplitude_one_le _ _ (ha.trans_le hx.1) (hEl x hx))
      (continuumAmplitude_one_le _ _ (ha.trans_le hy.1) (hEl y hy))
      (continuumAmplitude_sq_coefficient _ _ (ha.trans_le hx.1) (hEl x hx))
      (continuumAmplitude_sq_coefficient _ _ (ha.trans_le hy.1) (hEl y hy))
      (hKa l hlA x hx y hy)
    exact h.trans (by nlinarith [mul_nonneg (sq_nonneg l) (abs_nonneg (y-x))])
  · intro E hE
    exact continuumPeriod_phase_trace E l q (ha.trans_le hE.1) (hEl E hE)
      (by linarith [hreal E hE l hlbox])
  · intro E hE
    exact continuumPeriod_det E l q (ha.trans_le hE.1) (hEl E hE)

theorem continuum_uniform_gap_data (a b : ℝ) (ha : 0<a) (hab : a≤b)
    (hregular : ∀ E∈Icc a b, Real.sin (Real.sqrt E)≠0) :
    ∃ delta : ℝ, 0<delta ∧ ∃ Q : ℕ, 2≤Q ∧ ∃ c C w B K : ℝ,
      0<c ∧ 0<C ∧ 0<w ∧ 0<B ∧ 0<K ∧
      ∀ l∈Ioo (0:ℝ) delta, ∀ q : ℕ, Q≤q →
        QuantitativeGapData a b (c*(q:ℝ)) (C*(q:ℝ)) (w*l) (K*l) (B*l^2)
          (fun E => continuumAmplitude E l) (fun E => continuumEnergyPhase E l q)
          (fun E => continuumPeriod E l q) := by
  have hc : ContinuousOn (fun E : ℝ => |Real.sin (Real.sqrt E)|) (Icc a b) := by fun_prop
  obtain ⟨E0,hE0,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc
  exact continuum_uniform_gap_data_of_sine_bound a b |Real.sin (Real.sqrt E0)| ha hab
    (abs_pos.mpr (hregular E0 hE0)) (fun E hE => hmin hE)
end ACInstability.Floquet
