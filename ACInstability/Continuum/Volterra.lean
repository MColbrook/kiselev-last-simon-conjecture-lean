/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.IntegralODE
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Bielecki's exponential weighting makes the actual measurable-coefficient
Volterra map contracting on every finite interval. The fixed point and its
uniqueness are obtained from Mathlib's kernel-checked contraction theorem;
the change of variables is an explicit invertible multiplication of curves.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped Topology

namespace ACInstability.IntegralODE

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

def weightCurve {a b : ℝ} (c : ℝ) (f : C(Icc a b,H)) : C(Icc a b,H) where
  toFun t := Real.exp (c*t.1) • f t
  continuous_toFun :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul f.continuous

@[simp] theorem weightCurve_apply {a b : ℝ} (c : ℝ) (f : C(Icc a b,H)) (t : Icc a b) :
    weightCurve c f t=Real.exp (c*t.1) • f t := rfl

theorem weightCurve_add {a b : ℝ} (c d : ℝ) (f : C(Icc a b,H)) :
    weightCurve c (weightCurve d f)=weightCurve (c+d) f := by
  ext t
  simp only [weightCurve_apply,smul_smul,← Real.exp_add,← add_mul]

@[simp] theorem weightCurve_zero {a b : ℝ} (f : C(Icc a b,H)) : weightCurve 0 f=f := by
  ext t
  simp only [weightCurve_apply,zero_mul,Real.exp_zero,one_smul]

theorem weightCurve_neg_cancel {a b : ℝ} (c : ℝ) (f : C(Icc a b,H)) :
    weightCurve c (weightCurve (-c) f)=f := by
  rw [weightCurve_add,add_neg_cancel,weightCurve_zero]

theorem extend_weightCurve_of_mem {a b t : ℝ} (hab : a≤b) (c : ℝ)
    (f : C(Icc a b,H)) (ht : t∈Icc a b) :
    extendCurve hab (weightCurve c f) t=Real.exp (c*t) • extendCurve hab f t := by
  rw [extendCurve_of_mem hab _ ht,weightCurve_apply,extendCurve_of_mem hab _ ht]

theorem integral_exp_mul_real (a b c : ℝ) (hc : c≠0) :
    (∫ s in a..b, Real.exp (c*s))=(Real.exp (c*b)-Real.exp (c*a))/c := by
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (c*x)/c) (Real.exp (c*s)) s := by
    simpa only [Function.comp_def,mul_one,mul_div_cancel_right₀ _ hc] using
      (((Real.hasDerivAt_exp (c*s)).comp s ((hasDerivAt_id s).const_mul c)).div_const c)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)
  simpa only [← sub_div] using hi

def weightedPicard {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ t : ℝ ∂volume.restrict (Icc a b), ‖A t‖≤M)
    (c : ℝ) (u₀ : H) (f : C(Icc a b,H)) : C(Icc a b,H) :=
  weightCurve (-c) (picard hab hM A hA hAM u₀ (weightCurve c f))

theorem weighted_integrand_bound {a b M t : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H) (hAt : ‖A t‖≤M) (c : ℝ)
    (f g : C(Icc a b,H)) (ht : t∈Icc a b) :
    ‖A t (extendCurve hab (weightCurve c f) t)-A t (extendCurve hab (weightCurve c g) t)‖≤
      M*Real.exp (c*t)*‖f-g‖ := by
  rw [← map_sub,extend_weightCurve_of_mem hab c f ht,
    extend_weightCurve_of_mem hab c g ht,← smul_sub]
  change ‖A t (Real.exp (c*t) • extendCurve hab (f-g) t)‖≤_
  rw [map_smul,norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc
    _≤Real.exp (c*t)*(M*‖f-g‖) := mul_le_mul_of_nonneg_left
      (((A t).le_opNorm _).trans
        (mul_le_mul hAt (norm_extendCurve_le hab (f-g) t) (norm_nonneg _) hM))
      (Real.exp_nonneg _)
    _=M*Real.exp (c*t)*‖f-g‖ := by ring

theorem weightedPicard_norm_sub_le {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M)
    (c : ℝ) (hc : 0<c) (u₀ : H) (f g : C(Icc a b,H)) :
    ‖weightedPicard hab hM A hA hAM c u₀ f-weightedPicard hab hM A hA hAM c u₀ g‖≤
      (M/c)*‖f-g‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hfi : IntervalIntegrable (fun s => A s (extendCurve hab (weightCurve c f) s))
      volume a t.1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((coefficient_curve_integrableOn hab hM A hA hAM (weightCurve c f)).mono_set
        (Icc_subset_Icc le_rfl t.2.2))
  have hgi : IntervalIntegrable (fun s => A s (extendCurve hab (weightCurve c g) s))
      volume a t.1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((coefficient_curve_integrableOn hab hM A hA hAM (weightCurve c g)).mono_set
        (Icc_subset_Icc le_rfl t.2.2))
  change ‖weightCurve (-c) (picard hab hM A hA hAM u₀ (weightCurve c f)) t-
    weightCurve (-c) (picard hab hM A hA hAM u₀ (weightCurve c g)) t‖≤_
  rw [weightCurve_apply,weightCurve_apply,← smul_sub,norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _),picard_apply,picard_apply,
    add_sub_add_left_eq_sub,← intervalIntegral.integral_sub hfi hgi]
  have hwhole : ∀ᵐ s : ℝ, s∈Icc a b → ‖A s‖≤M :=
    (ae_restrict_iff' measurableSet_Icc).mp hAM
  have hb : Continuous (fun s : ℝ => M*Real.exp (c*s)*‖f-g‖) := by fun_prop
  have hn : ‖∫ s in a..t.1,
      (A s (extendCurve hab (weightCurve c f) s)-A s (extendCurve hab (weightCurve c g) s))‖≤
      ∫ s in a..t.1, M*Real.exp (c*s)*‖f-g‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le t.2.1 _ (hb.intervalIntegrable a t.1)
    filter_upwards [hwhole] with s hs hst
    exact weighted_integrand_bound hab hM A (hs ⟨hst.1.le,hst.2.trans t.2.2⟩) c f g
      ⟨hst.1.le,hst.2.trans t.2.2⟩
  have hfactor : (∫ s in a..t.1, M*Real.exp (c*s)*‖f-g‖)=
      (M*‖f-g‖)*((Real.exp (c*t.1)-Real.exp (c*a))/c) := by
    have hfun : (fun s : ℝ => M*Real.exp (c*s)*‖f-g‖)=
        (fun s => (M*‖f-g‖)*Real.exp (c*s)) := by funext s; ring
    rw [hfun,intervalIntegral.integral_const_mul,integral_exp_mul_real a t.1 c hc.ne']
  have hcancel : Real.exp ((-c)*t.1)*Real.exp (c*t.1)=1 := by
    rw [← Real.exp_add]
    have hz : (-c)*t.1+c*t.1=0 := by ring
    rw [hz,Real.exp_zero]
  calc
    _≤Real.exp ((-c)*t.1)*((M*‖f-g‖)*((Real.exp (c*t.1)-Real.exp (c*a))/c)) :=
      mul_le_mul_of_nonneg_left (hn.trans_eq hfactor) (Real.exp_nonneg _)
    _≤Real.exp ((-c)*t.1)*((M*‖f-g‖)*(Real.exp (c*t.1)/c)) := by
      gcongr
      exact sub_le_self _ (Real.exp_nonneg _)
    _=(M/c)*‖f-g‖ := by
      calc
        _=((M/c)*‖f-g‖)*(Real.exp ((-c)*t.1)*Real.exp (c*t.1)) := by ring
        _=(M/c)*‖f-g‖ := by rw [hcancel,mul_one]

theorem weightedPicard_contracting {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M)
    (c : ℝ) (hc : 0<c) (hMc : M<c) (u₀ : H) :
    ContractingWith (Real.toNNReal (M/c)) (weightedPicard hab hM A hA hAM c u₀) := by
  have hq : 0≤M/c := div_nonneg hM hc.le
  constructor
  · exact_mod_cast (show (Real.toNNReal (M/c):ℝ)<1 by
      rw [Real.coe_toNNReal _ hq]
      exact (div_lt_one hc).mpr hMc)
  · apply LipschitzWith.of_dist_le_mul
    intro f g
    simpa only [dist_eq_norm,Real.coe_toNNReal _ hq] using
      weightedPicard_norm_sub_le hab hM A hA hAM c hc u₀ f g

/-- Genuine existence and uniqueness on every finite interval for a bounded
measurable linear coefficient. There is no small-interval hypothesis. -/
theorem existsUnique_integral_solution {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M)
    (u₀ : H) :
    ∃! f : C(Icc a b,H), ∀ t : Icc a b,
      f t=u₀+∫ s in a..t.1, A s (extendCurve hab f s) := by
  let c : ℝ := 2*(M+1)
  have hc : 0<c := by dsimp [c]; linarith
  have hMc : M<c := by dsimp [c]; linarith
  let Q := weightedPicard hab hM A hA hAM c u₀
  have hQ : ContractingWith (Real.toNNReal (M/c)) Q :=
    weightedPicard_contracting hab hM A hA hAM c hc hMc u₀
  let Y := ContractingWith.fixedPoint Q hQ
  let X := weightCurve c Y
  have hPX : picard hab hM A hA hAM u₀ X=X := by
    have hh := congrArg (weightCurve c) hQ.fixedPoint_isFixedPt
    change weightCurve c (weightCurve (-c) (picard hab hM A hA hAM u₀
      (weightCurve c Y)))=weightCurve c Y at hh
    simpa only [weightCurve_neg_cancel] using hh
  refine ⟨X,?_,?_⟩
  · intro t
    exact (congrArg (fun f : C(Icc a b,H) => f t) hPX).symm
  · intro f hf
    have hfP : picard hab hM A hA hAM u₀ f=f := by
      ext t
      exact (hf t).symm
    have hfQ : Q (weightCurve (-c) f)=weightCurve (-c) f := by
      change weightCurve (-c) (picard hab hM A hA hAM u₀
        (weightCurve c (weightCurve (-c) f)))=weightCurve (-c) f
      rw [weightCurve_neg_cancel,hfP]
    have hy : weightCurve (-c) f=Y := hQ.fixedPoint_unique hfQ
    have hx := congrArg (weightCurve c) hy
    simpa only [weightCurve_neg_cancel] using hx

def solutionOn {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M) (u₀ : H) : C(Icc a b,H) :=
  Classical.choose (existsUnique_integral_solution hab hM A hA hAM u₀)

theorem solutionOn_spec {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M)
    (u₀ : H) (t : Icc a b) :
    solutionOn hab hM A hA hAM u₀ t=
      u₀+∫ s in a..t.1, A s (extendCurve hab (solutionOn hab hM A hA hAM u₀) s) :=
  (Classical.choose_spec (existsUnique_integral_solution hab hM A hA hAM u₀)).1 t

theorem solutionOn_unique {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M)
    (u₀ : H) (f : C(Icc a b,H))
    (hf : ∀ t : Icc a b, f t=u₀+∫ s in a..t.1, A s (extendCurve hab f s)) :
    f=solutionOn hab hM A hA hAM u₀ :=
  (Classical.choose_spec (existsUnique_integral_solution hab hM A hA hAM u₀)).2 f hf

theorem solutionOn_integral_eq {a b M t : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M)
    (u₀ : H) (ht : t∈Icc a b) :
    extendCurve hab (solutionOn hab hM A hA hAM u₀) t=
      u₀+∫ s in a..t, A s (extendCurve hab (solutionOn hab hM A hA hAM u₀) s) := by
  rw [extendCurve_of_mem hab _ ht]
  exact solutionOn_spec hab hM A hA hAM u₀ ⟨t,ht⟩

theorem solutionOn_initial {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M) (u₀ : H) :
    solutionOn hab hM A hA hAM u₀ ⟨a,le_rfl,hab⟩=u₀ := by
  simpa only [intervalIntegral.integral_same,add_zero] using
    solutionOn_spec hab hM A hA hAM u₀ ⟨a,le_rfl,hab⟩

theorem hasDerivAt_ae_of_integral_eq {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M)
    (u₀ : H) (f : C(Icc a b,H))
    (hf : ∀ t : Icc a b, f t=u₀+∫ s in a..t.1, A s (extendCurve hab f s)) :
    ∀ᵐ t : ℝ, t∈Ioo a b → HasDerivAt (extendCurve hab f) (A t (extendCurve hab f t)) t := by
  have hi : IntervalIntegrable (fun s => A s (extendCurve hab f s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (coefficient_curve_integrableOn hab hM A hA hAM f)
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht htab
  have hd := (ht (by rw [uIcc_of_le hab]; exact ⟨htab.1.le,htab.2.le⟩)
    a (by simp only [uIcc_of_le hab,mem_Icc,le_refl,true_and]; exact hab)).const_add u₀
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds htab.1 htab.2] with s hs
  rw [extendCurve_of_mem hab _ ⟨hs.1.le,hs.2.le⟩]
  exact hf ⟨s,hs.1.le,hs.2.le⟩

theorem solutionOn_hasDerivAt_ae {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M) (u₀ : H) :
    ∀ᵐ t : ℝ, t∈Ioo a b → HasDerivAt (extendCurve hab (solutionOn hab hM A hA hAM u₀))
      (A t (extendCurve hab (solutionOn hab hM A hA hAM u₀) t)) t :=
  hasDerivAt_ae_of_integral_eq hab hM A hA hAM u₀ _ (solutionOn_spec hab hM A hA hAM u₀)

def restrictRight {a b d : ℝ} (had : a≤d) (hdb : d≤b) (f : C(Icc a b,H)) :
    C(Icc a d,H) where
  toFun t := f ⟨t.1,t.2.1,t.2.2.trans hdb⟩
  continuous_toFun := f.continuous.comp
    (continuous_subtype_val.subtype_mk (fun t => ⟨t.2.1,t.2.2.trans hdb⟩))

theorem extend_restrictRight_of_mem {a b d t : ℝ} (hab : a≤b) (had : a≤d) (hdb : d≤b)
    (f : C(Icc a b,H)) (ht : t∈Icc a d) :
    extendCurve had (restrictRight had hdb f) t=extendCurve hab f t := by
  rw [extendCurve_of_mem had _ ht,extendCurve_of_mem hab _ ⟨ht.1,ht.2.trans hdb⟩]
  rfl

theorem restrictRight_integral_eq {a b d : ℝ} (hab : a≤b) (had : a≤d) (hdb : d≤b)
    (A : ℝ → H→L[ℝ]H) (u₀ : H) (f : C(Icc a b,H))
    (hf : ∀ t : Icc a b, f t=u₀+∫ s in a..t.1, A s (extendCurve hab f s)) :
    ∀ t : Icc a d, restrictRight had hdb f t=
      u₀+∫ s in a..t.1, A s (extendCurve had (restrictRight had hdb f) s) := by
  intro t
  change f ⟨t.1,t.2.1,t.2.2.trans hdb⟩=_
  rw [hf ⟨t.1,t.2.1,t.2.2.trans hdb⟩]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.2.1] at hs
  exact congrArg (A s)
    (extend_restrictRight_of_mem hab had hdb f ⟨hs.1,hs.2.trans t.2.2⟩).symm

/-- Restriction compatibility, even when different proved bounds are used
to construct the two solutions. It makes the half-line construction canonical. -/
theorem solutionOn_restrictRight {a b d M N : ℝ}
    (hab : a≤b) (had : a≤d) (hdb : d≤b) (hM : 0≤M) (hN : 0≤N)
    (A : ℝ → H→L[ℝ]H)
    (hAb : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAMb : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M)
    (hAd : AEStronglyMeasurable A (volume.restrict (Icc a d)))
    (hANd : ∀ᵐ s : ℝ ∂volume.restrict (Icc a d), ‖A s‖≤N) (u₀ : H) :
    restrictRight had hdb (solutionOn hab hM A hAb hAMb u₀)=
      solutionOn had hN A hAd hANd u₀ := by
  apply solutionOn_unique had hN A hAd hANd u₀
  exact restrictRight_integral_eq hab had hdb A u₀ _ (solutionOn_spec hab hM A hAb hAMb u₀)

section Map
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

def mapCurve {a b : ℝ} (L : H→L[ℝ]K) (f : C(Icc a b,H)) : C(Icc a b,K) :=
  ⟨fun t => L (f t),L.continuous.comp f.continuous⟩

theorem extend_mapCurve {a b : ℝ} (hab : a≤b) (L : H→L[ℝ]K)
    (f : C(Icc a b,H)) (t : ℝ) :
    extendCurve hab (mapCurve L f) t=L (extendCurve hab f t) := rfl

/-- A genuine continuous linear intertwiner carries the unique integral
solution to the unique target solution. The two coefficient bounds may differ. -/
theorem solutionOn_map {a b M N : ℝ} (hab : a≤b) (hM : 0≤M) (hN : 0≤N)
    (A : ℝ → H→L[ℝ]H) (B : ℝ → K→L[ℝ]K)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M)
    (hB : AEStronglyMeasurable B (volume.restrict (Icc a b)))
    (hBN : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖B s‖≤N)
    (L : H→L[ℝ]K)
    (hL : ∀ s∈Icc a b, ∀ u : H, L (A s u)=B s (L u)) (u₀ : H) :
    mapCurve L (solutionOn hab hM A hA hAM u₀)=
      solutionOn hab hN B hB hBN (L u₀) := by
  apply solutionOn_unique hab hN B hB hBN (L u₀)
  intro t
  let f := solutionOn hab hM A hA hAM u₀
  have hi : IntervalIntegrable (fun s => A s (extendCurve hab f s)) volume a t.1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((coefficient_curve_integrableOn hab hM A hA hAM f).mono_set
        (Icc_subset_Icc le_rfl t.2.2))
  change L (f t)=L u₀+∫ s in a..t.1, B s (extendCurve hab (mapCurve L f) s)
  rw [solutionOn_spec hab hM A hA hAM u₀ t,map_add,← L.intervalIntegral_comp_comm hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.2.1] at hs
  exact hL s ⟨hs.1,hs.2.trans t.2.2⟩ (extendCurve hab f s)

end Map

theorem eqOn_of_integral_eq {a b M : ℝ} (hab : a≤b) (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Icc a b), ‖A s‖≤M)
    (u₀ : H) (F G : ℝ → H) (hFc : ContinuousOn F (Icc a b))
    (hGc : ContinuousOn G (Icc a b))
    (hF : ∀ t∈Icc a b, F t=u₀+∫ s in a..t, A s (F s))
    (hG : ∀ t∈Icc a b, G t=u₀+∫ s in a..t, A s (G s)) :
    EqOn F G (Icc a b) := by
  let f : C(Icc a b,H) :=
    ⟨fun t => F t.1,hFc.comp_continuous continuous_subtype_val (fun t => t.property)⟩
  let g : C(Icc a b,H) :=
    ⟨fun t => G t.1,hGc.comp_continuous continuous_subtype_val (fun t => t.property)⟩
  have hf : ∀ t : Icc a b, f t=u₀+∫ s in a..t.1, A s (extendCurve hab f s) := by
    intro t
    change F t.1=_
    rw [hF t.1 t.property]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2.1] at hs
    exact congrArg (A s) (extendCurve_of_mem hab f ⟨hs.1,hs.2.trans t.2.2⟩).symm
  have hg : ∀ t : Icc a b, g t=u₀+∫ s in a..t.1, A s (extendCurve hab g s) := by
    intro t
    change G t.1=_
    rw [hG t.1 t.property]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.2.1] at hs
    exact congrArg (A s) (extendCurve_of_mem hab g ⟨hs.1,hs.2.trans t.2.2⟩).symm
  have hfg : f=g := (solutionOn_unique hab hM A hA hAM u₀ f hf).trans
    (solutionOn_unique hab hM A hA hAM u₀ g hg).symm
  intro t ht
  exact congrArg (fun h : C(Icc a b,H) => h ⟨t,ht⟩) hfg

/-- Genuine half-line uniqueness with only bounded a.e. measurable
coefficients. Neither solution needs a pointwise derivative. -/
theorem eqOn_of_integral_eq_on_Ici {M : ℝ} (hM : 0≤M)
    (A : ℝ → H→L[ℝ]H)
    (hA : AEStronglyMeasurable A (volume.restrict (Ici (0:ℝ))))
    (hAM : ∀ᵐ s : ℝ ∂volume.restrict (Ici (0:ℝ)), ‖A s‖≤M)
    (u₀ : H) (F G : ℝ → H) (hFc : ContinuousOn F (Ici (0:ℝ)))
    (hGc : ContinuousOn G (Ici (0:ℝ)))
    (hF : ∀ t : ℝ, 0≤t → F t=u₀+∫ s in 0..t, A s (F s))
    (hG : ∀ t : ℝ, 0≤t → G t=u₀+∫ s in 0..t, A s (G s)) :
    EqOn F G (Ici (0:ℝ)) := by
  intro t ht
  have hsub : Icc (0:ℝ) t⊆Ici (0:ℝ) := fun s hs => hs.1
  have hμ : volume.restrict (Icc (0:ℝ) t)≤volume.restrict (Ici (0:ℝ)) :=
    Measure.restrict_mono hsub le_rfl
  have hAi : AEStronglyMeasurable A (volume.restrict (Icc (0:ℝ) t)) := hA.mono_measure hμ
  have hAMi : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0:ℝ) t), ‖A s‖≤M :=
    hAM.filter_mono (ae_mono hμ)
  exact eqOn_of_integral_eq ht hM A hAi hAMi u₀ F G (hFc.mono hsub) (hGc.mono hsub)
    (fun s hs => hF s hs.1) (fun s hs => hG s hs.1) ⟨ht,le_rfl⟩

end ACInstability.IntegralODE
