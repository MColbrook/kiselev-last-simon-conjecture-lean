/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Spectral.ContinuumWeylCells
public import ACInstability.Continuum.RepresentativeIntegral
public import ACInstability.Continuum.MeasurableObservability
public import ACInstability.Spectral.MeasurableOperatorTransfer

/-! Actual Weyl states for every bounded measurable real potential.
The observation estimate uses genuine Sobolev integral equations and no
constant-cell hypothesis. The norm budgets are for the actual L2 vector. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped NNReal BigOperators Matrix LinearPMap

namespace ACInstability.Spectral
open ACInstability.Continuum

theorem h2_value_integral_interval (u : sobolevH2) (a b : ℝ≥0) (hab : a≤b) :
    continuousRepresentative (h2ToH1 u) b-continuousRepresentative (h2ToH1 u) a=
      ∫ s in (a:ℝ)..(b:ℝ), continuousRepresentative (h2FirstDerivative u) s := by
  rw [continuousRepresentative_ftc]
  change (∫ s in (a:ℝ)..(b:ℝ), (h2FirstDerivative u:HalfLineL2) s)=_
  have hμ : volume.restrict (Ioc (a:ℝ) b)≤halfLineMeasure :=
    Measure.restrict_mono (fun _ hs => a.property.trans_lt hs.1) le_rfl
  rw [intervalIntegral.integral_of_le (show (a:ℝ)≤b from hab),
    intervalIntegral.integral_of_le (show (a:ℝ)≤b from hab)]
  have he : (fun s => continuousRepresentative (h2FirstDerivative u) s)=ᵐ[
      volume.restrict (Ioc (a:ℝ) b)] (fun s => (h2FirstDerivative u:HalfLineL2) s) :=
    ae_mono hμ (continuousRepresentative_ae (h2FirstDerivative u))
  exact integral_congr_ae (Filter.EventuallyEq.symm he)

theorem h2_derivative_integral_interval (V : BoundedRealPotential) (u : sobolevH2)
    (f : sobolevH1) (heq : maximalExpression V u=(f:HalfLineL2))
    (a b : ℝ≥0) (hab : a≤b) :
    continuousRepresentative (h2FirstDerivative u) b-continuousRepresentative (h2FirstDerivative u) a=
      ∫ s in (a:ℝ)..(b:ℝ), ((V s:ℂ)*continuousRepresentative (h2ToH1 u) s-
        continuousRepresentative f s) := by
  rw [continuousRepresentative_ftc]
  change (∫ s in (a:ℝ)..(b:ℝ), (h2SecondDerivative u) s)=_
  have hμ : volume.restrict (Ioc (a:ℝ) b)≤halfLineMeasure :=
    Measure.restrict_mono (fun _ hs => a.property.trans_lt hs.1) le_rfl
  rw [intervalIntegral.integral_of_le (show (a:ℝ)≤b from hab),
    intervalIntegral.integral_of_le (show (a:ℝ)≤b from hab)]
  exact integral_congr_ae (ae_mono hμ (maximalExpression_second_derivative_ae V u f heq))

theorem general_continuumWeyl_integral_interval (V : BoundedRealPotential)
    (z : ℂ) (hz : z.im≠0) (a b : ℝ≥0) (hab : a≤b) :
    (continuumWeylValue V z hz b-continuumWeylValue V z hz a=
      ∫ s in (a:ℝ)..(b:ℝ), continuumWeylDerivative V z hz s) ∧
    (continuumWeylDerivative V z hz b-continuumWeylDerivative V z hz a=
      ∫ s in (a:ℝ)..(b:ℝ), ((V s:ℂ)-z)*continuumWeylValue V z hz s) := by
  refine ⟨h2_value_integral_interval (weylH2 V z hz) a b hab,?_⟩
  let u := weylH2 V z hz
  let f : sobolevH1 := z • h2ToH1 u
  have heq : maximalExpression V u=(f:HalfLineL2) := weylH2_homogeneous V z hz
  have h := h2_derivative_integral_interval V u f heq a b hab
  change continuumWeylDerivative V z hz b-continuumWeylDerivative V z hz a=_ at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro s _
  change (V s:ℂ)*continuousRepresentative (h2ToH1 u) s-continuousRepresentative f s=
    ((V s:ℂ)-z)*continuousRepresentative (h2ToH1 u) s
  dsimp only [f]
  rw [continuousRepresentative_smul]
  change (V s:ℂ)*continuousRepresentative (h2ToH1 u) s-
    z*continuousRepresentative (h2ToH1 u) s=_
  ring

theorem general_continuumWeyl_cell_observation (V : BoundedRealPotential)
    (z : ℂ) (hz : z.im≠0) (n : ℕ) :
    ‖continuumWeylValue V z hz n‖^2+‖continuumWeylDerivative V z hz n‖^2≤
      512*(1+(V.bound:ℝ)+‖z‖)^2*
        (∫ s in (0:ℝ)..1, ‖continuumWeylValue V z hz ((n:ℝ)+s)‖^2) := by
  let F : ℝ→ℂ := fun s => continuumWeylValue V z hz ((n:ℝ)+s)
  let G : ℝ→ℂ := fun s => continuumWeylDerivative V z hz ((n:ℝ)+s)
  let K : ℝ→ℂ := fun s => ((V ((n:ℝ)+s):ℂ)-z)*F s
  have hFc : Continuous F :=
    (continuousRepresentative (h2ToH1 (weylH2 V z hz))).continuous.comp
      (continuous_const.add continuous_id)
  have hGc : Continuous G :=
    (continuousRepresentative (h2FirstDerivative (weylH2 V z hz))).continuous.comp
      (continuous_const.add continuous_id)
  have hfg (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      F s=F 0+∫ t in (0:ℝ)..s, G t ∧ G s=G 0+∫ t in (0:ℝ)..s, K t := by
    let a : ℝ≥0 := ⟨n,Nat.cast_nonneg n⟩
    let b : ℝ≥0 := ⟨(n:ℝ)+s,add_nonneg (Nat.cast_nonneg n) hs.1⟩
    have hab : a≤b := by change (n:ℝ)≤(n:ℝ)+s; linarith [hs.1]
    obtain ⟨hf,hg⟩ := general_continuumWeyl_integral_interval V z hz a b hab
    have hshiftG := intervalIntegral.integral_comp_add_left
      (f:=fun t => continuumWeylDerivative V z hz t) (a:=(0:ℝ)) (b:=s) (n:ℝ)
    have hshiftK := intervalIntegral.integral_comp_add_left
      (f:=fun t => ((V t:ℂ)-z)*continuumWeylValue V z hz t) (a:=(0:ℝ)) (b:=s) (n:ℝ)
    simp only [add_zero] at hshiftG hshiftK
    change F s-continuumWeylValue V z hz n=
      ∫ t in (n:ℝ)..((n:ℝ)+s), continuumWeylDerivative V z hz t at hf
    change G s-continuumWeylDerivative V z hz n=
      ∫ t in (n:ℝ)..((n:ℝ)+s), ((V t:ℂ)-z)*continuumWeylValue V z hz t at hg
    rw [← hshiftG] at hf
    rw [← hshiftK] at hg
    constructor
    · simpa only [F,G,add_zero] using (sub_eq_iff_eq_add.mp hf).trans (add_comm _ _)
    · simpa only [F,G,K,add_zero] using (sub_eq_iff_eq_add.mp hg).trans (add_comm _ _)
  have hK : ∀ᵐ s : ℝ, s∈Ioc (0:ℝ) 1 → ‖K s‖≤((V.bound:ℝ)+‖z‖)*‖F s‖ := by
    filter_upwards [] with s hs
    change ‖((V ((n:ℝ)+s):ℂ)-z)*F s‖≤_
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _≤‖(V ((n:ℝ)+s):ℂ)‖+‖z‖ := norm_sub_le _ _
      _≤(V.bound:ℝ)+‖z‖ := by
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact add_le_add (V.abs_le ((n:ℝ)+s)
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) hs.1)) le_rfl
  have h := unit_interval_observability_of_integral F G K ((V.bound:ℝ)+‖z‖)
    (by positivity) hFc.continuousOn hGc.continuousOn
    (fun s hs => (hfg s hs).1) (fun s hs => (hfg s hs).2) hK
  simpa only [F,G,add_zero,add_assoc] using h

theorem general_continuumWeyl_prefix_state_bound (V : BoundedRealPotential)
    (z : ℂ) (hz : z.im≠0) (N : ℕ) :
    (∑ n∈Finset.range N, (‖continuumWeylValue V z hz n‖^2+
      ‖continuumWeylDerivative V z hz n‖^2))≤
      512*(1+(V.bound:ℝ)+‖z‖)^2*‖weylSolution V z‖^2 := by
  calc
    _≤∑ n∈Finset.range N, 512*(1+(V.bound:ℝ)+‖z‖)^2*
        (∫ s in (0:ℝ)..1, ‖continuumWeylValue V z hz ((n:ℝ)+s)‖^2) :=
      Finset.sum_le_sum (fun n _ => general_continuumWeyl_cell_observation V z hz n)
    _=512*(1+(V.bound:ℝ)+‖z‖)^2*(∑ n∈Finset.range N,
        ∫ s in (0:ℝ)..1, ‖continuumWeylValue V z hz ((n:ℝ)+s)‖^2) := by rw [Finset.mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left
      (continuousRepresentative_cell_integral_sum_le (h2ToH1 (weylH2 V z hz)) N) (by positivity)

def complexScalarHom : ℂ→ₐ[ℝ](ℂ→L[ℝ]ℂ) where
  toFun := complexScalarOperator
  map_one' := by ext w; simp [complexScalarOperator_apply]
  map_mul' z w := by ext u; simp [complexScalarOperator_apply,mul_assoc]
  map_zero' := by ext w; simp [complexScalarOperator_apply]
  map_add' z w := by ext u; simp [complexScalarOperator_apply,add_mul]
  commutes' r := by ext w; simp [complexScalarOperator_apply]

theorem complexScalarHom_continuous : Continuous complexScalarHom := by
  exact (complexScalarHom.toLinearMap.mkContinuous 1 (fun z => by
    change ‖complexScalarOperator z‖≤1*‖z‖
    simpa only [one_mul] using complexScalarOperator_norm_le z)).continuous

theorem general_continuumWeyl_transfer_state (V : BoundedRealPotential)
    (z : ℂ) (hz : z.im≠0) (x : ℝ) (hx : 0≤x) :
    GeneralTransfer.algebraTransfer V z x *ᵥ ![1,weylM V z]=
      ![continuumWeylValue V z hz x,continuumWeylDerivative V z hz x] := by
  let F := continuumWeylValue V z hz
  let G := continuumWeylDerivative V z hz
  have hFc : Continuous F := (continuousRepresentative (h2ToH1 (weylH2 V z hz))).continuous
  have hGc : Continuous G := (continuousRepresentative (h2FirstDerivative (weylH2 V z hz))).continuous
  have hF (t : ℝ) (ht : 0≤t) : F t=F 0+∫ s in (0:ℝ)..t, G s := by
    have h := (general_continuumWeyl_integral_interval V z hz 0 ⟨t,ht⟩ ht).1
    change F t-F 0=∫ s in (0:ℝ)..t, G s at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hG (t : ℝ) (ht : 0≤t) :
      G t=G 0+∫ s in (0:ℝ)..t, (V s • F s-complexScalarOperator z (F s)) := by
    have h := (general_continuumWeyl_integral_interval V z hz 0 ⟨t,ht⟩ ht).2
    change G t-G 0=∫ s in (0:ℝ)..t, ((V s:ℂ)-z)*F s at h
    rw [h |> sub_eq_iff_eq_add.mp]
    rw [add_comm]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    change ((V s:ℂ)-z)*F s=(V s:ℂ)*F s-z*F s
    ring
  have hp := pair_eq_general_operator_transfer V (complexScalarOperator z) F G
    hFc.continuousOn hGc.continuousOn hF hG x hx
  have hm := GeneralTransfer.map_algebraTransfer complexScalarHom complexScalarHom_continuous
    V z x hx
  have he (i j : Fin 2) :
      GeneralTransfer.algebraTransfer V (complexScalarOperator z) x i j=
        complexScalarOperator (GeneralTransfer.algebraTransfer V z x i j) := by
    have h := congrArg (fun M : GeneralTransfer.Mat (ℂ→L[ℝ]ℂ) => M i j) hm
    change complexScalarOperator (GeneralTransfer.algebraTransfer V z x i j)=
      GeneralTransfer.algebraTransfer V (complexScalarOperator z) x i j at h
    exact h.symm
  simp only [operatorMatrix_apply,he,complexScalarOperator_apply] at hp
  have hzeroF : F 0=1 := continuumWeylValue_zero V z hz
  have hzeroG : G 0=weylM V z := continuumWeylDerivative_zero V z hz
  rw [hzeroF,hzeroG] at hp
  funext i
  fin_cases i
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,F] using (congrArg Prod.fst hp).symm
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,G] using (congrArg Prod.snd hp).symm
end ACInstability.Spectral
