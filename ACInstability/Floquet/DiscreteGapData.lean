module
public import ACInstability.Floquet.UniformGapAux
public import ACInstability.Floquet.GapData

/-! Uniform gap data for the actual discrete last-site-barrier monodromy.
The oriented phase is minus the paper's phase because the discrete wave
number decreases with energy. All constants precede lambda, q and energy.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology NNReal Matrix Matrix.Norms.L2Operator
namespace ACInstability.Floquet
open Transfer

theorem discreteCell_energy_phase_trace (E l : ℝ) (q : ℕ) (hq : 1≤q)
    (hlo : -2<E) (hhi : E<2) :
    Matrix.trace (discreteCell E l (q-1))/2=
      discreteAmplitude E l*Real.cos (discreteEnergyPhase E l q) := by
  have hs := discrete_sine_pos E hlo hhi
  have hw : 2*Real.cos (discreteWave E)=E := by
    rw [discreteWave,Real.cos_arccos (by linarith) (by linarith)]
    ring
  have h := discreteCell_phase_trace (discreteWave E) l (q-1) hs.ne'
  rw [hw] at h
  have hq' : ((q-1:ℕ):ℝ)+1=(q:ℝ) := by exact_mod_cast Nat.sub_add_cancel hq
  simpa only [discreteAmplitude,discretePhase,discreteEnergyPhase,discreteBeta,hq'] using h

theorem discrete_uniform_gap_data (a b : ℝ) (ha : -2<a) (hb : b<2) (hab : a≤b) :
    ∃ delta : ℝ, 0<delta ∧ ∃ Q : ℕ, 2≤Q ∧ ∃ c C w B K : ℝ,
      0<c ∧ 0<C ∧ 0<w ∧ 0<B ∧ 0<K ∧
      ∀ l∈Ioo (0:ℝ) delta, ∀ q : ℕ, Q≤q →
        QuantitativeGapData a b (c*(q:ℝ)) (C*(q:ℝ)) (w*l) (K*l) (B*l^2)
          (fun E => discreteAmplitude E l) (fun E => -discreteEnergyPhase E l q)
          (fun E => discreteCell E l (q-1)) := by
  let R := max (-a) b
  have hR : R<2 := max_lt (by linarith) hb
  have hsub : Icc a b⊆Icc (-R) R := by
    intro E hE
    have hRa : -a≤R := le_max_left _ _
    have hRb : b≤R := le_max_right _ _
    exact ⟨by linarith [hE.1],hE.2.trans hRb⟩
  obtain ⟨Kw,Bp,hKw,hBp⟩ := discrete_phase_lipschitz_constants hR
  obtain ⟨Ca,Ka,hCa,hKa⟩ := discreteCoefficient_compact_controls a b ha hb
  obtain ⟨Q0,hQ0⟩ := exists_nat_ge (4*(Bp:ℝ)+2)
  let Q := max Q0 2
  obtain ⟨delta,hd,hdelta,hsmall⟩ := small_gap_parameters 1 (1/4) (1/4) ((Ka:ℝ)+1)
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
  let upper := Real.sqrt (Ca:ℝ)+1
  have hupper : 0<upper := by dsimp [upper]; positivity
  have hupperSq : (Ca:ℝ)≤upper^2 := by
    dsimp [upper]
    nlinarith [Real.sq_sqrt Ca.coe_nonneg,Real.sqrt_nonneg (Ca:ℝ)]
  refine ⟨delta,hd,Q,Nat.le_max_right _ _,1/4,(Kw:ℝ)+Bp+1,1/4,(Ka:ℝ)+1,upper,
    by norm_num,by positivity,by norm_num,by positivity,hupper,?_⟩
  intro l hl q hq
  have hq2 : 2≤q := (Nat.le_max_right _ _).trans hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hqpos : (0:ℝ)<q := by linarith
  have hlpos : 0<l := hl.1
  have hlbox : l∈Icc (0:ℝ) 1 := ⟨hl.1.le,hl.2.le.trans hdelta⟩
  have hq0 : (Q0:ℝ)≤q := by exact_mod_cast (le_max_left Q0 2).trans hq
  have hBpSmall : (Bp:ℝ)≤(q:ℝ)/4 := by linarith
  have hsmall' := hsmall l hl q hq2
  have hwaveC : ContinuousOn discreteWave (Icc a b) := hKw.continuousOn.mono hsub
  have hbetaC : ContinuousOn (fun E : ℝ => discreteBeta (E,l)) (Icc a b) :=
    hBp.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun E hE => ⟨hsub hE,hlbox⟩)
  refine {
    c_pos := by positivity
    C_pos := by positivity
    r_pos := by positivity
    s_pos := mul_pos hupper hlpos
    L_nonneg := by positivity
    r_le_half := hsmall'.1
    lip_le := hsmall'.2
    phase_cont := ?_
    phase_bounds := ?_
    amp_one_le := fun E _ => discreteAmplitude_one_le E l
    amp_sq_lower := ?_
    amp_sq_upper := ?_
    amp_lipschitz := ?_
    halftrace := ?_
    det_one := ?_ }
  · change ContinuousOn (fun E => -((q:ℝ)*discreteWave E+discreteBeta (E,l))) (Icc a b)
    exact ((hwaveC.const_mul (q:ℝ)).add hbetaC).neg
  · intro x hx y hy hxy
    have hlo := discreteEnergyPhase_difference_lower hR (hsub hx) (hsub hy) hxy hlbox Bp hBp q
    have hup := discreteEnergyPhase_difference_upper (hsub hx) (hsub hy) hlbox Kw Bp hKw hBp q
    have hdxy : |x-y|=y-x := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
    rw [hdxy] at hup
    have hlow : (1/4)*(q:ℝ)*(y-x)≤((q:ℝ)/2-Bp)*(y-x) := by
      have h := mul_le_mul_of_nonneg_right
        (show (q:ℝ)/4≤(q:ℝ)/2-Bp by linarith) (sub_nonneg.mpr hxy)
      convert h using 1 <;> ring
    have hrate : (q:ℝ)*Kw+Bp≤((Kw:ℝ)+Bp+1)*(q:ℝ) := by
      nlinarith [Bp.coe_nonneg]
    have huprate := mul_le_mul_of_nonneg_right hrate (sub_nonneg.mpr hxy)
    have hplain := (le_abs_self (discreteEnergyPhase x l q-discreteEnergyPhase y l q)).trans hup
    constructor
    · linarith [hlow.trans hlo]
    · linarith [hplain.trans huprate]
  · intro E hE
    exact discreteAmplitude_sq_lower E l (ha.trans_le hE.1) (hE.2.trans_lt hb)
  · intro E hE
    rw [discreteAmplitude_sq]
    have h := mul_le_mul_of_nonneg_left ((hCa E hE).trans hupperSq) (sq_nonneg l)
    nlinarith
  · intro x hx y hy
    have h := amplitude_difference_of_squared_coefficient (fun E => discreteAmplitude E l)
      discreteAmplitudeCoefficient l (Ka:ℝ) x y (discreteAmplitude_one_le _ _) (discreteAmplitude_one_le _ _)
      (discreteAmplitude_sq _ _) (discreteAmplitude_sq _ _) (hKa x hx y hy)
    exact h.trans (by nlinarith [mul_nonneg (sq_nonneg l) (abs_nonneg (y-x))])
  · intro E hE
    simpa only [Real.cos_neg] using discreteCell_energy_phase_trace E l q (by omega)
      (ha.trans_le hE.1) (hE.2.trans_lt hb)
  · intro E _
    simpa only [discreteCell] using ACInstability.discrete_period_det E l (q-1)
end ACInstability.Floquet
