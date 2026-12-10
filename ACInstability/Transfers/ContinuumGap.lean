module

public import ACInstability.Transfers.ContinuumPhase

/-! Uniform continuum gap windows away from the free resonances
sin(sqrt E)=0. Constants are explicit once a compact interval and a positive
lower sine bound are supplied. Every power is of a genuine ODE period. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix Matrix.Norms.L2Operator NNReal
open Set
open ACInstability.Background

namespace ACInstability.Transfer

theorem continuum_shifted_sine_lower {a E l σ : ℝ} (ha : 0<a) (hEa : a≤E)
    (hl : 0≤l) (hlhalf : l≤a/2) (_hσ : 0<σ)
    (hsine : σ≤|Real.sin (Real.sqrt E)|) (hsmall : l≤σ*Real.sqrt a/2) :
    σ/2≤|Real.sin (Real.sqrt (E-l))| := by
  have hE : 0<E := ha.trans_le hEa
  have hEl : 0<E-l := by linarith
  have hmono : Real.sqrt (E-l)≤Real.sqrt E := Real.sqrt_le_sqrt (by linarith)
  have hden : Real.sqrt a≤Real.sqrt E+Real.sqrt (E-l) := by
    linarith [Real.sqrt_le_sqrt hEa,Real.sqrt_nonneg (E-l)]
  have hprod : (Real.sqrt E-Real.sqrt (E-l))*(Real.sqrt E+Real.sqrt (E-l))=l := by
    nlinarith [Real.sq_sqrt hE.le,Real.sq_sqrt hEl.le]
  have hmul : (Real.sqrt E-Real.sqrt (E-l))*Real.sqrt a≤l := by
    nlinarith [mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr hmono)]
  have hdiff : Real.sqrt E-Real.sqrt (E-l)≤σ/2 :=
    (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr ha)).mp (by nlinarith [hmul,hsmall])
  have hsin := Real.abs_sin_sub_sin_le (Real.sqrt E) (Real.sqrt (E-l))
  rw [abs_of_nonneg (sub_nonneg.mpr hmono)] at hsin
  have htriangle : |Real.sin (Real.sqrt E)|≤
      |Real.sin (Real.sqrt E)-Real.sin (Real.sqrt (E-l))|+|Real.sin (Real.sqrt (E-l))| := by
    calc
      _ = |(Real.sin (Real.sqrt E)-Real.sin (Real.sqrt (E-l)))+Real.sin (Real.sqrt (E-l))| := by
        rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  linarith

theorem continuumAmplitude_uniform_lower {a b E l σ : ℝ} (ha : 0<a)
    (hE : E∈Icc a b) (hl : 0≤l) (hlhalf : l≤a/2) (hσ : 0<σ)
    (hsine : σ≤|Real.sin (Real.sqrt E)|) (hsmall : l≤σ*Real.sqrt a/2) :
    1+σ^2*l^2/(16*b^2)≤continuumAmplitude E l^2 := by
  have hEpos : 0<E := ha.trans_le hE.1
  have hb : 0<b := hEpos.trans_le hE.2
  have hlE : l<E := by linarith [hE.1]
  have hs := continuum_shifted_sine_lower ha hE.1 hl hlhalf hσ hsine hsmall
  have hsquare : σ^2/4≤(Real.sin (Real.sqrt (E-l)))^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0≤σ/2) hs 2
    rw [sq_abs] at h
    nlinarith
  have hproduct : E*(E-l)≤b*b :=
    mul_le_mul hE.2 (by linarith [hE.2]) (by linarith) hb.le
  have hden : 4*E*(E-l)≤4*b^2 := by nlinarith
  have hEl : 0<E-l := sub_pos.mpr hlE
  have hdenpos : 0<4*E*(E-l) := by positivity
  have hnum := mul_le_mul_of_nonneg_left hsquare (sq_nonneg l)
  have hquot : σ^2*l^2/(16*b^2)≤l^2*(Real.sin (Real.sqrt (E-l)))^2/(4*E*(E-l)) := by
    calc
      _ = (l^2*(σ^2/4))/(4*b^2) := by ring
      _ ≤ (l^2*(Real.sin (Real.sqrt (E-l)))^2)/(4*b^2) :=
        (div_le_div_iff_of_pos_right (by positivity)).mpr hnum
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hdenpos hden
  rw [continuumAmplitude_sq E l hEpos hlE]
  linarith

theorem continuumPeriod_gap_growth {a b E l σ : ℝ} (ha : 0<a)
    (hE : E∈Icc a b) (hl : 0<l) (hlhalf : l≤a/2) (hσ : 0<σ)
    (hsine : σ≤|Real.sin (Real.sqrt E)|) (hsmall : l≤σ*Real.sqrt a/2)
    (hu : l≤4*b/σ) (hreal : 0<continuumRealPart (E,l)) (q : ℕ) (m : ℤ)
    (hnear : |continuumEnergyPhase E l q-(m:ℝ)*Real.pi|≤(σ/(8*b))*l) (r : ℕ) :
    Real.exp ((σ/(16*b))*l*(r:ℝ))≤‖continuumPeriod E l q^r‖ := by
  have hEpos : 0<E := ha.trans_le hE.1
  have hb : 0<b := hEpos.trans_le hE.2
  have hlE : l<E := by linarith [hE.1]
  have hup : (σ/(8*b))*l≤1/2 := by
    have hmul := (le_div_iff₀ hσ).mp hu
    rw [show (σ/(8*b))*l=(σ*l)/(8*b) by ring]
    apply (div_le_iff₀ (by positivity : 0<8*b)).mpr
    nlinarith
  have hamp : 1+4*((σ/(8*b))*l)^2≤continuumAmplitude E l^2 := by
    have h := continuumAmplitude_uniform_lower ha hE hl.le hlhalf hσ hsine hsmall
    have heq : 4*((σ/(8*b))*l)^2=σ^2*l^2/(16*b^2) := by
      field_simp [hb.ne']; ring
    rwa [heq]
  have h := phase_hyperbolic_power_lower (continuumPeriod E l q) (continuumAmplitude E l)
    (continuumEnergyPhase E l q) ((σ/(8*b))*l) (continuumPeriod_det E l q hEpos hlE)
    (by positivity) hup hamp (continuumPeriod_phase_trace E l q hEpos hlE hreal) m hnear r
  have heq : ((σ/(8*b))*l)/2*(r:ℝ)=(σ/(16*b))*l*(r:ℝ) := by ring
  rwa [heq] at h

/-- Joint constants used by the actual step grid. The phase and gap bounds
hold uniformly on the same closed lambda box. In particular no derivative
or Floquet-growth hypothesis is passed in by a caller. -/
theorem continuum_phase_gap_constants (a b σ : ℝ) (ha : 0<a) (hab : a≤b) (hσ : 0<σ)
    (hsine : ∀ E∈Icc a b, σ≤|Real.sin (Real.sqrt E)|) :
    ∃ l0 : ℝ, 0<l0 ∧ l0≤a/2 ∧ ∃ K B : ℝ≥0,
      LipschitzOnWith K Real.sqrt (Icc a b) ∧
      LipschitzOnWith B continuumBeta ((Icc a b)×ˢ(Icc (0:ℝ) l0)) ∧
      ∀ E∈Icc a b, ∀ l∈Ioc (0:ℝ) l0, ∀ q : ℕ, ∀ m : ℤ,
        |continuumEnergyPhase E l q-(m:ℝ)*Real.pi|≤(σ/(8*b))*l →
        ∀ r : ℕ, Real.exp ((σ/(16*b))*l*(r:ℝ))≤‖continuumPeriod E l q^r‖ := by
  obtain ⟨d,hd,hdhalf,K,B,hreal,hK,hB⟩ := continuum_phase_lipschitz_constants a b ha
  have hb : 0<b := ha.trans_le hab
  let l0 := min d (min (σ*Real.sqrt a/2) (4*b/σ))
  have hl0 : 0<l0 := lt_min hd (lt_min (by positivity) (by positivity))
  have hld : l0≤d := min_le_left _ _
  refine ⟨l0,hl0,hld.trans hdhalf,K,B,hK,hB.mono ?_,?_⟩
  · intro p hp
    exact ⟨hp.1,⟨hp.2.1,hp.2.2.trans hld⟩⟩
  · intro E hE l hl q m hnear r
    have hld' : l≤d := hl.2.trans hld
    have hls : l≤σ*Real.sqrt a/2 :=
      hl.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hlu : l≤4*b/σ :=
      hl.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact continuumPeriod_gap_growth ha hE hl.1 (hld'.trans hdhalf) hσ (hsine E hE)
      hls hlu (by linarith [hreal E hE l ⟨hl.1.le,hld'⟩]) q m hnear r

end ACInstability.Transfer
