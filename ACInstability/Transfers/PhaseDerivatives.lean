module

public import ACInstability.Transfers.ContinuumGap
public import ACInstability.Transfers.DiscretePhase
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Actual ordinary energy derivatives of the phase functions, including
at the endpoints of compact energy intervals and singleton intervals.
Compactness is applied to derivatives of functions smooth on neighborhoods,
so these assertions do not infer endpoint derivatives from restricted
Lipschitz bounds. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped NNReal
open Set

namespace ACInstability.Transfer

@[expose] def energyPartial (f : ℝ×ℝ→ℝ) (p : ℝ×ℝ) : ℝ :=
  fderiv ℝ f p (1,0)

theorem energyPartial_hasDerivAt (f : ℝ×ℝ→ℝ) (p : ℝ×ℝ)
    (hf : ContDiffAt ℝ 1 f p) :
    HasDerivAt (fun E : ℝ => f (E,p.2)) (energyPartial f p) p.1 := by
  have hp : HasDerivAt (fun E : ℝ => (E,p.2)) (1,0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  simpa only [Function.comp_def,energyPartial] using
    hf.differentiableAt_one.hasFDerivAt.comp_hasDerivAt p.1 hp

theorem compact_energyPartial_bound (f : ℝ×ℝ→ℝ) (s : Set (ℝ×ℝ))
    (hs : IsCompact s) (hf : ∀ p∈s, ContDiffAt ℝ 1 f p) :
    ∃ B : ℝ≥0, ∀ p∈s, |energyPartial f p|≤B := by
  have hc : ContinuousOn (energyPartial f) s := by
    intro p hp
    exact (((hf p hp).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨⟨|C|+1,by positivity⟩,?_⟩
  intro p hp
  change |energyPartial f p|≤|C|+1
  have h := hC p hp
  rw [Real.norm_eq_abs] at h
  linarith [le_abs_self C]

theorem continuumBeta_contDiffAt (E l : ℝ) (hE : 0<E) (hlE : l<E)
    (hreal : 0<continuumRealPart (E,l)) : ContDiffAt ℝ 1 continuumBeta (E,l) := by
  have hopen : IsOpen continuumPhaseDomain :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_fst)
  have hmem : (E,l)∈continuumPhaseDomain := ⟨hE,hlE⟩
  have hR := continuumRealPart_contDiffOn.contDiffAt (hopen.mem_nhds hmem)
  have hI := continuumImagPart_contDiffOn.contDiffAt (hopen.mem_nhds hmem)
  exact (hI.div hR hreal.ne').arctan

theorem continuum_phase_derivative_controls (a b : ℝ) (ha : 0<a) :
    ∃ l0 : ℝ, 0<l0 ∧ l0≤a/2 ∧ ∃ B : ℝ≥0,
      ∀ E∈Icc a b, ∀ l∈Icc (0:ℝ) l0, ∀ q : ℕ,
        HasDerivAt (fun x => continuumEnergyPhase x l q)
          ((q:ℝ)/(2*Real.sqrt E)+energyPartial continuumBeta (E,l)) E ∧
        (q:ℝ)/(2*Real.sqrt b)-B ≤ deriv (fun x => continuumEnergyPhase x l q) E ∧
        deriv (fun x => continuumEnergyPhase x l q) E ≤ (q:ℝ)/(2*Real.sqrt a)+B := by
  obtain ⟨l0,hl0,hlhalf,K,D,hreal,hK,hD⟩ := continuum_phase_lipschitz_constants a b ha
  have hbeta (p : ℝ×ℝ) (hp : p∈(Icc a b)×ˢ(Icc (0:ℝ) l0)) :
      ContDiffAt ℝ 1 continuumBeta p :=
    continuumBeta_contDiffAt p.1 p.2 (ha.trans_le hp.1.1)
      (by linarith [hp.1.1,hp.2.2.trans hlhalf]) (by linarith [hreal p.1 hp.1 p.2 hp.2])
  obtain ⟨B,hB⟩ := compact_energyPartial_bound continuumBeta _
    (isCompact_Icc.prod isCompact_Icc) hbeta
  refine ⟨l0,hl0,hlhalf,B,?_⟩
  intro E hE l hl q
  have hEpos : 0<E := ha.trans_le hE.1
  have hb : 0<b := hEpos.trans_le hE.2
  have hd := ((Real.hasDerivAt_sqrt hEpos.ne').const_mul (q:ℝ)).add
    (energyPartial_hasDerivAt continuumBeta (E,l) (hbeta (E,l) ⟨hE,hl⟩))
  change HasDerivAt (fun x : ℝ => (q:ℝ)*Real.sqrt x+continuumBeta (x,l))
    ((q:ℝ)*(1/(2*Real.sqrt E))+energyPartial continuumBeta (E,l)) E at hd
  have hphase : HasDerivAt (fun x => continuumEnergyPhase x l q)
      ((q:ℝ)/(2*Real.sqrt E)+energyPartial continuumBeta (E,l)) E := by
    simpa only [continuumEnergyPhase,Pi.add_apply,mul_one_div] using hd
  refine ⟨hphase,?_⟩
  rw [hphase.deriv]
  have hbpart := abs_le.mp (hB (E,l) ⟨hE,hl⟩)
  have hlo : (q:ℝ)/(2*Real.sqrt b)≤(q:ℝ)/(2*Real.sqrt E) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg q) (by positivity)
      (by linarith [Real.sqrt_le_sqrt hE.2])
  have hhi : (q:ℝ)/(2*Real.sqrt E)≤(q:ℝ)/(2*Real.sqrt a) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg q) (by positivity)
      (by linarith [Real.sqrt_le_sqrt hE.1])
  constructor <;> linarith

/-- Equation `phase-bounds` for continuum ordinary derivatives, with one
uniform q threshold and every point of the compact energy set covered. -/
theorem continuum_phase_derivative_bounds (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    ∃ l0 : ℝ, 0<l0 ∧ l0≤a/2 ∧ ∃ Q : ℕ, ∃ c C : ℝ, 0<c ∧ 0<C ∧
      ∀ E∈Icc a b, ∀ l∈Icc (0:ℝ) l0, ∀ q : ℕ, Q≤q →
        c*(q:ℝ)≤|deriv (fun x => continuumEnergyPhase x l q) E| ∧
        |deriv (fun x => continuumEnergyPhase x l q) E|≤C*(q:ℝ) := by
  obtain ⟨l0,hl0,hlhalf,B,hB⟩ := continuum_phase_derivative_controls a b ha
  have hb : 0<b := ha.trans_le hab
  obtain ⟨Q,hQ⟩ := exists_nat_ge (4*(B:ℝ)*Real.sqrt b+1)
  let c : ℝ := 1/(4*Real.sqrt b)
  let C : ℝ := 1/(2*Real.sqrt a)+B
  have hc : 0<c := by dsimp [c]; positivity
  have hC : 0<C := add_pos_of_pos_of_nonneg (by positivity) B.coe_nonneg
  refine ⟨l0,hl0,hlhalf,Q,c,C,hc,hC,?_⟩
  intro E hE l hl q hq
  obtain ⟨hd,hlo,hhi⟩ := hB E hE l hl q
  have hqQ : (Q:ℝ)≤q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by nlinarith [B.coe_nonneg,Real.sqrt_nonneg b]
  have hsmall : (B:ℝ)≤(q:ℝ)/(4*Real.sqrt b) :=
    (le_div_iff₀ (by positivity : 0<4*Real.sqrt b)).mpr (by nlinarith)
  have hlow : c*(q:ℝ)≤deriv (fun x => continuumEnergyPhase x l q) E := by
    dsimp [c]
    have heq : (q:ℝ)/(2*Real.sqrt b)=2*((q:ℝ)/(4*Real.sqrt b)) := by ring
    rw [heq] at hlo
    have heq' : 1/(4*Real.sqrt b)*(q:ℝ)=(q:ℝ)/(4*Real.sqrt b) := by ring
    rw [heq']
    linarith
  have hpos : 0≤deriv (fun x => continuumEnergyPhase x l q) E :=
    (mul_nonneg hc.le (Nat.cast_nonneg q)).trans hlow
  rw [abs_of_nonneg hpos]
  refine ⟨hlow,?_⟩
  have hscale : (B:ℝ)≤B*(q:ℝ) := by nlinarith [B.coe_nonneg,hq1]
  dsimp [C]
  have heq : (1/(2*Real.sqrt a)+(B:ℝ))*(q:ℝ)=
      (q:ℝ)/(2*Real.sqrt a)+B*(q:ℝ) := by ring
  rw [heq]
  linarith

@[expose] def discreteWaveSlope (E : ℝ) : ℝ :=
  -(1/Real.sqrt (1-(E/2)^2))*(1/2)

@[expose] def discreteWaveLift (p : ℝ×ℝ) : ℝ := discreteWave p.1

theorem discreteWave_hasDerivAt (E : ℝ) (hlo : -2<E) (hhi : E<2) :
    HasDerivAt discreteWave (discreteWaveSlope E) E := by
  have h := (Real.hasDerivAt_arccos (by linarith : E/2≠-1) (by linarith : E/2≠1)).comp E
    ((hasDerivAt_id E).div_const 2)
  change HasDerivAt discreteWave (discreteWaveSlope E) E at h
  exact h

theorem discreteWaveSlope_le_neg_half (E : ℝ) (hlo : -2<E) (hhi : E<2) :
    discreteWaveSlope E≤-1/2 := by
  have hpositive : 0<1-(E/2)^2 := by
    nlinarith [mul_pos (by linarith : 0<1+E/2) (by linarith : 0<1-E/2)]
  have hsqrt : Real.sqrt (1-(E/2)^2)≤1 := by
    calc
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (E/2)])
      _ = 1 := Real.sqrt_one
  have hinv : (1:ℝ)≤1/Real.sqrt (1-(E/2)^2) :=
    (le_div_iff₀ (Real.sqrt_pos.mpr hpositive)).mpr (by simpa only [one_mul] using hsqrt)
  dsimp [discreteWaveSlope]
  nlinarith

theorem discreteWaveLift_contDiffAt (E l : ℝ) (hlo : -2<E) (hhi : E<2) :
    ContDiffAt ℝ 1 discreteWaveLift (E,l) := by
  have hd : ContDiffAt ℝ 1 (fun p : ℝ×ℝ => p.1/2) (E,l) := contDiffAt_fst.div_const 2
  have ha : ContDiffAt ℝ 1 Real.arccos (E/2) :=
    Real.contDiffAt_arccos (by linarith : E/2≠-1) (by linarith : E/2≠1)
  have h := ha.comp (E,l) hd
  change ContDiffAt ℝ 1 discreteWaveLift (E,l) at h
  exact h

theorem discreteBeta_contDiffAt (E l : ℝ) (hlo : -2<E) (hhi : E<2) :
    ContDiffAt ℝ 1 discreteBeta (E,l) := by
  have hw : ContDiffAt ℝ 1 (fun p : ℝ×ℝ => discreteWave p.1) (E,l) :=
    discreteWaveLift_contDiffAt E l hlo hhi
  have hs : 0<Real.sin (discreteWave E) := by
    exact Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr (by linarith))
      (Real.arccos_lt_pi.mpr (by linarith))
  have hn : 2*Real.sin (discreteWave E)≠0 := ne_of_gt (mul_pos (by norm_num) hs)
  exact ((contDiffAt_snd.div (contDiffAt_const.mul hw.sin) hn).arctan)

theorem discrete_phase_derivative_controls (R : ℝ) (hR : R<2) :
    ∃ K B : ℝ≥0, ∀ E∈Icc (-R) R, ∀ l∈Icc (0:ℝ) 1, ∀ q : ℕ,
      HasDerivAt (fun x => discreteEnergyPhase x l q)
        ((q:ℝ)*energyPartial discreteWaveLift (E,l)+energyPartial discreteBeta (E,l)) E ∧
      -((q:ℝ)*K+B)≤deriv (fun x => discreteEnergyPhase x l q) E ∧
      deriv (fun x => discreteEnergyPhase x l q) E≤-(q:ℝ)/2+B := by
  let s := (Icc (-R) R)×ˢ(Icc (0:ℝ) 1)
  have hw (p : ℝ×ℝ) (hp : p∈s) : ContDiffAt ℝ 1 discreteWaveLift p :=
    discreteWaveLift_contDiffAt p.1 p.2 (by linarith [hp.1.1]) (by linarith [hp.1.2])
  have hb (p : ℝ×ℝ) (hp : p∈s) : ContDiffAt ℝ 1 discreteBeta p :=
    discreteBeta_contDiffAt p.1 p.2 (by linarith [hp.1.1]) (by linarith [hp.1.2])
  obtain ⟨K,hK⟩ := compact_energyPartial_bound discreteWaveLift s (isCompact_Icc.prod isCompact_Icc) hw
  obtain ⟨B,hB⟩ := compact_energyPartial_bound discreteBeta s (isCompact_Icc.prod isCompact_Icc) hb
  refine ⟨K,B,?_⟩
  intro E hE l hl q
  have hmem : (E,l)∈s := ⟨hE,hl⟩
  have hwd := energyPartial_hasDerivAt discreteWaveLift (E,l) (hw (E,l) hmem)
  have hbd := energyPartial_hasDerivAt discreteBeta (E,l) (hb (E,l) hmem)
  have hd : HasDerivAt (fun x => discreteEnergyPhase x l q)
      ((q:ℝ)*energyPartial discreteWaveLift (E,l)+energyPartial discreteBeta (E,l)) E := by
    have hd0 := (hwd.const_mul (q:ℝ)).add hbd
    change HasDerivAt (fun x : ℝ => (q:ℝ)*discreteWave x+discreteBeta (x,l))
      ((q:ℝ)*energyPartial discreteWaveLift (E,l)+energyPartial discreteBeta (E,l)) E at hd0
    exact hd0
  refine ⟨hd,?_⟩
  rw [hd.deriv]
  have hweq : energyPartial discreteWaveLift (E,l)=discreteWaveSlope E :=
    hwd.unique (discreteWave_hasDerivAt E (by linarith [hE.1]) (by linarith [hE.2]))
  have hneg : energyPartial discreteWaveLift (E,l)≤-1/2 := by
    rw [hweq]
    exact discreteWaveSlope_le_neg_half E (by linarith [hE.1]) (by linarith [hE.2])
  have hwabs := abs_le.mp (hK (E,l) hmem)
  have hbabs := abs_le.mp (hB (E,l) hmem)
  have hlow := mul_le_mul_of_nonneg_left hwabs.1 (Nat.cast_nonneg (α:=ℝ) q)
  have hhigh := mul_le_mul_of_nonneg_left hneg (Nat.cast_nonneg (α:=ℝ) q)
  constructor <;> nlinarith

/-- Equation `phase-bounds` for the discrete ordinary derivatives, including
both compact endpoints, lambda=0, and a single uniform q threshold. -/
theorem discrete_phase_derivative_bounds (R : ℝ) (hR : R<2) :
    ∃ Q : ℕ, ∃ c C : ℝ, 0<c ∧ 0<C ∧
      ∀ E∈Icc (-R) R, ∀ l∈Icc (0:ℝ) 1, ∀ q : ℕ, Q≤q →
        c*(q:ℝ)≤|deriv (fun x => discreteEnergyPhase x l q) E| ∧
        |deriv (fun x => discreteEnergyPhase x l q) E|≤C*(q:ℝ) := by
  obtain ⟨K,B,hB⟩ := discrete_phase_derivative_controls R hR
  obtain ⟨Q,hQ⟩ := exists_nat_ge (4*(B:ℝ)+1)
  refine ⟨Q,1/4,(K:ℝ)+B+1,by norm_num,by positivity,?_⟩
  intro E hE l hl q hq
  obtain ⟨hd,hlo,hhi⟩ := hB E hE l hl q
  have hqQ : (Q:ℝ)≤q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by linarith [B.coe_nonneg]
  have hsmall : (B:ℝ)≤(q:ℝ)/4 := by linarith
  have hnonpos : deriv (fun x => discreteEnergyPhase x l q) E≤0 := by linarith
  rw [abs_of_nonpos hnonpos]
  have hscale : (B:ℝ)≤B*(q:ℝ) := by nlinarith [B.coe_nonneg,hq1]
  constructor <;> nlinarith

end ACInstability.Transfer
