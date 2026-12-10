module
public import ACInstability.Floquet.Sampling
public import ACInstability.Floquet.WholeLineFTC
public import ACInstability.Floquet.InhomogeneousObservability

/-! Actual global L² identities and canonical Sobolev-value cell integrals.
All scalar functions below agree almost everywhere with the corresponding
genuine Lebesgue L² vectors. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal BigOperators
namespace ACInstability.Floquet.WholeLine

theorem wholeLineL2_norm_sq (u : WholeLineL2) : ‖u‖^2=∫ x,‖u x‖^2 := by
  calc
    _=RCLike.re ⟪u,u⟫_ℂ := norm_sq_eq_re_inner u
    _=RCLike.re (∫ x,⟪u x,u x⟫_ℂ) := by rw [L2.inner_def]
    _=∫ x,RCLike.re ⟪u x,u x⟫_ℂ := (integral_re (L2.integrable_inner u u)).symm
    _=_ := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [RCLike.inner_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        RCLike.re_eq_complex_re,Complex.ofReal_re]

theorem wholeLineL2_integrable_norm_sq (u : WholeLineL2) :
    Integrable (fun x => ‖u x‖^2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

theorem wholeLineL2_norm_intervalIntegrable (u : WholeLineL2) (x y : ℝ) :
    IntervalIntegrable (fun t => ‖u t‖) volume x y := (wholeLineL2_intervalIntegrable u x y).norm

theorem wholeLineL2_norm_sq_intervalIntegrable (u : WholeLineL2) (x y : ℝ) :
    IntervalIntegrable (fun t => ‖u t‖^2) volume x y :=
  (wholeLineL2_integrable_norm_sq u).intervalIntegrable

theorem value_norm_sq_integrable (u : sobolevH1) :
    Integrable (fun x => ‖value u x‖^2) volume := by
  apply (wholeLineL2_integrable_norm_sq (u:WholeLineL2)).congr
  filter_upwards [value_ae u] with x hx
  rw [hx]

theorem integral_value_norm_sq (u : sobolevH1) :
    (∫ x,‖value u x‖^2)=‖(u:WholeLineL2)‖^2 := by
  rw [wholeLineL2_norm_sq]
  apply integral_congr_ae
  filter_upwards [value_ae u] with x hx
  rw [hx]

theorem value_norm_sq_intervalIntegrable (u : sobolevH1) (x y : ℝ) :
    IntervalIntegrable (fun t => ‖value u t‖^2) volume x y :=
  (value_norm_sq_integrable u).intervalIntegrable

theorem residual_point_observation (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2) (x : ℝ) :
    ‖value (h2ToH1 u) x‖^2+‖derivativeValue u x‖^2≤
      1024*(1+(V.bound:ℝ)+|E|)^2*
        ((∫ t in x..x+1,‖value (h2ToH1 u) t‖^2)+
         ∫ t in x..x+1,‖residual V E u t‖^2) := by
  let f := residual V E u
  let F : ℝ → ℂ := fun s => value (h2ToH1 u) (x+s)
  let G : ℝ → ℂ := fun s => derivativeValue u (x+s)
  let K : ℝ → ℂ := fun s => ((V (x+s):ℂ)-(E:ℂ))*F s-f (x+s)
  let R : ℝ → ℝ := fun s => ‖f (x+s)‖
  let M := (V.bound:ℝ)+|E|
  have hM : 0≤M := add_nonneg V.bound.property (abs_nonneg E)
  have hRi : IntervalIntegrable R volume 0 1 := by
    simpa only [R,sub_self,add_sub_cancel_left] using
      (wholeLineL2_norm_intervalIntegrable f x (x+1)).comp_add_left x
  have hRi2 : IntervalIntegrable (fun s => R s^2) volume 0 1 := by
    simpa only [R,sub_self,add_sub_cancel_left] using
      (wholeLineL2_norm_sq_intervalIntegrable f x (x+1)).comp_add_left x
  have hFc : ContinuousOn F (Icc (0:ℝ) 1) :=
    ((value_continuous (h2ToH1 u)).comp (continuous_const.add continuous_id)).continuousOn
  have hGc : ContinuousOn G (Icc (0:ℝ) 1) :=
    ((value_continuous (h2FirstDerivative u)).comp (continuous_const.add continuous_id)).continuousOn
  have hF (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : F t=F 0+∫ s in 0..t,G s := by
    have h := (residual_state_integral V E u x (x+t) (by linarith [ht.1])).1
    have hi : (∫ s in 0..t,G s)=∫ s in x..x+t,derivativeValue u s := by
      dsimp only [G]
      rw [intervalIntegral.integral_comp_add_left,add_zero]
    rw [← hi] at h
    change value (h2ToH1 u) (x+t)=value (h2ToH1 u) (x+0)+∫ s in 0..t,G s
    rw [add_zero]
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hG (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : G t=G 0+∫ s in 0..t,K s := by
    have h := (residual_state_integral V E u x (x+t) (by linarith [ht.1])).2
    have hi : (∫ s in 0..t,K s)=
        ∫ s in x..x+t,((V s:ℂ)-(E:ℂ))*value (h2ToH1 u) s-f s := by
      simpa only [K,F,add_zero] using
        intervalIntegral.integral_comp_add_left
          (f:=fun s => ((V s:ℂ)-(E:ℂ))*value (h2ToH1 u) s-f s) (a:=0) (b:=t) x
    rw [← hi] at h
    change derivativeValue u (x+t)=derivativeValue u (x+0)+∫ s in 0..t,K s
    rw [add_zero]
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hK : ∀ᵐ s : ℝ,s∈Ioc (0:ℝ) 1 → ‖K s‖≤M*‖F s‖+R s := by
    filter_upwards with s hs
    have hc : ‖(V (x+s):ℂ)-(E:ℂ)‖≤M := by
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by dsimp [M]; linarith [V.abs_le (x+s)])
    exact (norm_sub_le _ _).trans (by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) le_rfl)
  have h := Floquet.forced_unit_interval_observability F G K R M hM (fun s => norm_nonneg _)
    hRi hRi2 hFc hGc hF hG hK
  dsimp only [F,G,R,M] at h
  rw [intervalIntegral.integral_comp_add_left (f:=fun s => ‖value (h2ToH1 u) s‖^2) x,
    intervalIntegral.integral_comp_add_left (f:=fun s => ‖f s‖^2) x,add_zero] at h
  simpa only [add_assoc] using h

def observationDensity (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2) (t : ℝ) : ℝ :=
  ‖value (h2ToH1 u) t‖^2+‖residual V E u t‖^2

def observationConstant (V : BoundedRealPotential) (E : ℝ) : ℝ :=
  1024*(1+(V.bound:ℝ)+|E|)^2

theorem observationDensity_integrable (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2) :
    Integrable (observationDensity V E u) volume :=
  (value_norm_sq_integrable (h2ToH1 u)).add (wholeLineL2_integrable_norm_sq (residual V E u))

theorem observationDensity_nonneg (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2) (t : ℝ) :
    0≤observationDensity V E u t := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem observationConstant_nonneg (V : BoundedRealPotential) (E : ℝ) :
    0≤observationConstant V E := by unfold observationConstant; positivity

theorem sampled_state_cell_bound (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2)
    (q : ℝ) (hq : 1≤q) (k : ℤ) :
    ‖value (h2ToH1 u) ((k:ℝ)*q)‖^2+‖derivativeValue u ((k:ℝ)*q)‖^2≤
      observationConstant V E*(∫ t in Floquet.periodCell q k,observationDensity V E u t) := by
  let x := (k:ℝ)*q
  have hi := observationDensity_integrable V E u
  have hp := residual_point_observation V E u x
  have hv := value_norm_sq_intervalIntegrable (h2ToH1 u) x (x+1)
  have hf := wholeLineL2_norm_sq_intervalIntegrable (residual V E u) x (x+1)
  have hsum : (∫ t in x..x+1,observationDensity V E u t)=
      (∫ t in x..x+1,‖value (h2ToH1 u) t‖^2)+∫ t in x..x+1,‖residual V E u t‖^2 :=
    intervalIntegral.integral_add hv hf
  rw [← hsum] at hp
  have hord : x≤((k:ℝ)+1)*q := by dsimp [x]; nlinarith
  have hupper : x+1≤((k:ℝ)+1)*q := by dsimp [x]; nlinarith
  have hm := intervalIntegral.integral_mono_interval (μ:=volume) (c:=x) (d:=((k:ℝ)+1)*q)
    le_rfl (by linarith : x≤x+1) hupper
      (Eventually.of_forall (observationDensity_nonneg V E u)) hi.intervalIntegrable
  have hcell : (∫ t in x..((k:ℝ)+1)*q,observationDensity V E u t)=
      ∫ t in Floquet.periodCell q k,observationDensity V E u t :=
    intervalIntegral.integral_of_le hord
  rw [hcell] at hm
  exact hp.trans (mul_le_mul_of_nonneg_left hm (observationConstant_nonneg V E))

theorem sampled_state_mem_l2 (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2)
    (q : ℝ) (hq : 1≤q) :
    Memℓp (fun k : ℤ => value (h2ToH1 u) ((k:ℝ)*q)) 2 ∧
    Memℓp (fun k : ℤ => derivativeValue u ((k:ℝ)*q)) 2 := by
  have hq0 : 0<q := by linarith
  have hmem (g : ℤ → ℂ)
      (hg : ∀ k,‖g k‖^2≤‖value (h2ToH1 u) ((k:ℝ)*q)‖^2+‖derivativeValue u ((k:ℝ)*q)‖^2) :
      Memℓp g 2 :=
    Floquet.cell_sampling_mem_l2 q hq0 (observationDensity V E u)
      (observationDensity_integrable V E u) (observationDensity_nonneg V E u)
      g (observationConstant V E) (observationConstant_nonneg V E)
      (fun k => (hg k).trans (sampled_state_cell_bound V E u q hq k))
  exact ⟨hmem _ (fun k => le_add_of_nonneg_right (sq_nonneg _)),
    hmem _ (fun k => le_add_of_nonneg_left (sq_nonneg _))⟩

def sampledValue (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2) (q : ℝ) (hq : 1≤q) :
    Floquet.Lattice := ⟨_,(sampled_state_mem_l2 V E u q hq).1⟩

def sampledDerivative (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2) (q : ℝ) (hq : 1≤q) :
    Floquet.Lattice := ⟨_,(sampled_state_mem_l2 V E u q hq).2⟩

@[simp] theorem sampledValue_apply (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2)
    (q : ℝ) (hq : 1≤q) (k : ℤ) : sampledValue V E u q hq k=value (h2ToH1 u) ((k:ℝ)*q) := rfl

@[simp] theorem sampledDerivative_apply (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2)
    (q : ℝ) (hq : 1≤q) (k : ℤ) : sampledDerivative V E u q hq k=derivativeValue u ((k:ℝ)*q) := rfl

end ACInstability.Floquet.WholeLine
