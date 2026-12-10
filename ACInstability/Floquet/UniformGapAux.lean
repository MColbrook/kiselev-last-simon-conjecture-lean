module
public import ACInstability.Transfers.ExactPhaseRegularity

/-! Uniform scalar estimates for the actual-model gap-data builders. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology NNReal Matrix Matrix.Norms.L2Operator
namespace ACInstability.Floquet
open Transfer

theorem small_gap_parameters (d c w B : ℝ) (hd : 0<d) (hc : 0<c)
    (hw : 0<w) (hB : 0<B) :
    ∃ delta : ℝ, 0<delta ∧ delta≤d ∧ ∀ l∈Ioo (0:ℝ) delta, ∀ q : ℕ, 2≤q →
      w*l≤1/2 ∧ B*l^2≤(2/Real.pi)*(w*l)*(c*(q:ℝ)) := by
  let delta := min d (min (1/(2*w)) (((2/Real.pi)*w*c)/B))
  have hdelta : 0<delta := lt_min hd (lt_min (by positivity) (by positivity))
  refine ⟨delta,hdelta,min_le_left _ _,?_⟩
  intro l hl q hq
  have hwl : l≤1/(2*w) :=
    hl.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hBl : l≤((2/Real.pi)*w*c)/B :=
    hl.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcancel : w*(1/(2*w))=1/2 := by field_simp [hw.ne']
  have hr := mul_le_mul_of_nonneg_left hwl hw.le
  rw [hcancel] at hr
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hscale : c≤c*(q:ℝ) := le_mul_of_one_le_right hc.le hq1
  have hprod := (le_div_iff₀ hB).mp hBl
  refine ⟨hr,?_⟩
  calc
    B*l^2=(l*B)*l := by ring
    _≤((2/Real.pi)*w*c)*l := mul_le_mul_of_nonneg_right hprod hl.1.le
    _=((2/Real.pi)*(w*l))*c := by ring
    _≤_ := mul_le_mul_of_nonneg_left hscale
      (mul_nonneg (by positivity) (mul_nonneg hw.le hl.1.le))

theorem amplitude_difference_of_squared_coefficient (amp A : ℝ → ℝ)
    (l K x y : ℝ) (hx : 1≤amp x) (hy : 1≤amp y)
    (hsx : amp x^2=1+l^2*A x) (hsy : amp y^2=1+l^2*A y)
    (hA : |A y-A x|≤K*|y-x|) : |amp y-amp x|≤K*l^2*|y-x| := by
  have hsum : 1≤amp y+amp x := by linarith
  have hfac : |amp y-amp x| * (amp y+amp x)=l^2 * |A y-A x| := by
    calc
      _=|amp y-amp x| * |amp y+amp x| := by
        rw [abs_of_nonneg (show 0≤amp y+amp x by linarith)]
      _=|(amp y-amp x)*(amp y+amp x)| := (abs_mul _ _).symm
      _=|l^2*(A y-A x)| := by congr 1; nlinarith [hsx,hsy]
      _=_ := by rw [abs_mul,abs_of_nonneg (sq_nonneg l)]
  calc
    |amp y-amp x|≤|amp y-amp x| * (amp y+amp x) :=
      le_mul_of_one_le_right (abs_nonneg _) hsum
    _=l^2*|A y-A x| := hfac
    _≤l^2*(K*|y-x|) := mul_le_mul_of_nonneg_left hA (sq_nonneg l)
    _=_ := by ring

def discreteAmplitude (E l : ℝ) : ℝ :=
  Real.sqrt (1+(l/(2*Real.sin (discreteWave E)))^2)
def discreteAmplitudeCoefficient (E : ℝ) : ℝ := 1/(4*Real.sin (discreteWave E)^2)

theorem discreteAmplitude_sq (E l : ℝ) :
    discreteAmplitude E l^2=1+l^2*discreteAmplitudeCoefficient E := by
  rw [discreteAmplitude,Real.sq_sqrt (by positivity)]
  simp [discreteAmplitudeCoefficient,div_pow,mul_pow]
  ring

theorem discreteAmplitude_one_le (E l : ℝ) : 1≤discreteAmplitude E l := by
  change 1≤Real.sqrt (1+(l/(2*Real.sin (discreteWave E)))^2)
  calc
    1=Real.sqrt 1 := Real.sqrt_one.symm
    _≤_ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (l/(2*Real.sin (discreteWave E)))])

theorem discrete_sine_pos (E : ℝ) (hlo : -2<E) (hhi : E<2) :
    0<Real.sin (discreteWave E) :=
  Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr (by linarith))
    (Real.arccos_lt_pi.mpr (by linarith))

theorem discreteCoefficient_lower (E : ℝ) (hlo : -2<E) (hhi : E<2) :
    1/4≤discreteAmplitudeCoefficient E := by
  have hpos := discrete_sine_pos E hlo hhi
  have hsq : Real.sin (discreteWave E)^2≤1 :=
    (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sin_le_one _)
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem discreteAmplitude_sq_lower (E l : ℝ) (hlo : -2<E) (hhi : E<2) :
    1+4*((1/4)*l)^2≤discreteAmplitude E l^2 := by
  rw [discreteAmplitude_sq]
  have h := mul_le_mul_of_nonneg_left (discreteCoefficient_lower E hlo hhi) (sq_nonneg l)
  nlinarith

theorem discreteCoefficient_contDiffOn :
    ContDiffOn ℝ 1 discreteAmplitudeCoefficient (Ioo (-2:ℝ) 2) := by
  intro E hE
  have hw : ContDiffAt ℝ 1 discreteWave E :=
    (Real.contDiffAt_arccos (by linarith [hE.1]) (by linarith [hE.2])).comp E
      (contDiffAt_id.div_const 2)
  have hs := discrete_sine_pos E hE.1 hE.2
  have hfour : ContDiffAt ℝ 1 (fun _ : ℝ => (4:ℝ)) E := contDiffAt_const
  exact (contDiffAt_const.div (hfour.mul (hw.sin.pow 2)) (by positivity)).contDiffWithinAt

theorem discreteCoefficient_compact_controls (a b : ℝ) (ha : -2<a) (hb : b<2) :
    ∃ C K : ℝ≥0, (∀ E∈Icc a b, discreteAmplitudeCoefficient E≤C) ∧
      ∀ x∈Icc a b, ∀ y∈Icc a b,
        |discreteAmplitudeCoefficient y-discreteAmplitudeCoefficient x|≤K*|y-x| := by
  have hsub : Icc a b⊆Ioo (-2:ℝ) 2 := fun E hE => ⟨ha.trans_le hE.1,hE.2.trans_lt hb⟩
  have hf := discreteCoefficient_contDiffOn.mono hsub
  obtain ⟨K,hK⟩ := hf.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨⟨|C|+1,by positivity⟩,K,?_,?_⟩
  · intro E hE
    have h := hC E hE
    rw [Real.norm_eq_abs] at h
    change discreteAmplitudeCoefficient E≤|C|+1
    exact (le_abs_self _).trans (h.trans (by linarith [le_abs_self C]))
  · intro x hx y hy
    simpa only [Real.dist_eq] using hK.dist_le_mul y hy x hx

theorem continuumCoefficient_compact_lipschitz (a b : ℝ) (ha : 0<a) :
    ∃ K : ℝ≥0, ∀ l∈Icc (0:ℝ) (a/2), ∀ x∈Icc a b, ∀ y∈Icc a b,
      |continuumAmplitudeCoefficient (y,l)-continuumAmplitudeCoefficient (x,l)|≤K*|y-x| := by
  let s := Icc a b×ˢIcc (0:ℝ) (a/2)
  have hsub : s⊆continuumPhaseDomain := by
    intro p hp
    exact ⟨ha.trans_le hp.1.1,by linarith [hp.1.1,hp.2.2]⟩
  have hf := (continuumAmplitudeCoefficient_contDiffOn_all 1).mono hsub
  obtain ⟨K,hK⟩ := hf.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨K,?_⟩
  intro l hl x hx y hy
  simpa only [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_left (abs_nonneg (y-x))] using
    hK.dist_le_mul (x:=(y,l)) (y:=(x,l)) ⟨hy,hl⟩ ⟨hx,hl⟩

theorem continuumAmplitude_sq_coefficient (E l : ℝ) (hE : 0<E) (hlE : l<E) :
    continuumAmplitude E l^2=1+l^2*continuumAmplitudeCoefficient (E,l) := by
  rw [continuumAmplitude_sq E l hE hlE]
  dsimp [continuumAmplitudeCoefficient]
  ring

theorem continuumAmplitude_one_le (E l : ℝ) (hE : 0<E) (hlE : l<E) :
    1≤continuumAmplitude E l := by
  have hs := continuumAmplitude_sq E l hE hlE
  have ha : 0≤continuumAmplitude E l := Real.sqrt_nonneg _
  have hterm : 0≤l^2*Real.sin (Real.sqrt (E-l))^2/(4*E*(E-l)) := by positivity
  nlinarith
end ACInstability.Floquet
