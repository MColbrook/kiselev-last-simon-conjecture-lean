/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.Volterra
public import ACInstability.Continuum.MeasurableSystem
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A commuting bounded operator kills an actual measurable-coefficient
Schrodinger integral solution when it kills its initial state. This uses
proved Volterra uniqueness, with no supplied ODE uniqueness assumption. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory

namespace ACInstability.Spectral
open ACInstability.Continuum
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

omit [NormedSpace ℂ H] [IsScalarTower ℝ ℂ H] in
theorem intervalIntegral_pair {F G : ℝ→H} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b) :
    (∫ s in a..b, (F s,G s))=((∫ s in a..b, F s),(∫ s in a..b, G s)) := by
  simp only [intervalIntegral,integral_pair hF.1 hG.1,integral_pair hF.2 hG.2,
    Prod.sub_def]

theorem operator_kills_integral_of_commute (Q B : H→L[ℂ]H)
    (hQB : Q*B=B*Q) (V : BoundedRealPotential) (F G : ℝ→H)
    (hFc : ContinuousOn F (Ici (0:ℝ))) (hGc : ContinuousOn G (Ici (0:ℝ)))
    (hF : ∀ x : ℝ, 0≤x → F x=F 0+∫ s in (0:ℝ)..x, G s)
    (hG : ∀ x : ℝ, 0≤x → G x=G 0+∫ s in (0:ℝ)..x, (V s • F s-B (F s)))
    (hQF : Q (F 0)=0) (hQG : Q (G 0)=0) (x : ℝ) (hx : 0≤x) :
    Q (F x)=0 ∧ Q (G x)=0 := by
  let A : ℝ→(H×H)→L[ℝ](H×H) :=
    fun s => secondOrderCoefficient (V s) (B.restrictScalars ℝ)
  let Y : ℝ→H×H := fun s => (F s,G s)
  let L : (H×H)→L[ℝ](H×H) := (Q.prodMap Q).restrictScalars ℝ
  have hcomm (u : H) : Q (B u)=B (Q u) :=
    congrArg (fun T : H→L[ℂ]H => T u) hQB
  have hLA (s : ℝ) (u : H×H) : L (A s u)=A s (L u) := by
    change (Q u.2,Q (V s • u.1-B u.1))=(Q u.2,V s • Q u.1-B (Q u.1))
    rw [map_sub,ContinuousLinearMap.map_smul_of_tower,hcomm]
  have hInt (t : ℝ) (ht : 0≤t) : IntervalIntegrable (fun s => A s (Y s)) volume 0 t := by
    have hsub : Icc (0:ℝ) t⊆Ici (0:ℝ) := fun _ hs => hs.1
    have hFu : ContinuousOn F (uIcc (0:ℝ) t) := by
      simpa only [uIcc_of_le ht] using hFc.mono hsub
    have hgi : IntervalIntegrable G volume 0 t :=
      (hGc.mono hsub).intervalIntegrable_of_Icc ht
    have hbc : ContinuousOn (fun s => B (F s)) (Icc (0:ℝ) t) :=
      B.continuous.comp_continuousOn (hFc.mono hsub)
    have hfi : IntervalIntegrable (fun s => V s • F s-B (F s)) volume 0 t :=
      ((V.intervalIntegrable_real 0 t le_rfl ht).smul_continuousOn hFu).sub
        (hbc.intervalIntegrable_of_Icc ht)
    exact ⟨hgi.1.prodMk hfi.1,hgi.2.prodMk hfi.2⟩
  have hY (t : ℝ) (ht : 0≤t) : Y t=Y 0+∫ s in (0:ℝ)..t, A s (Y s) := by
    have hI := hInt t ht
    have hgi : IntervalIntegrable G volume 0 t :=
      ⟨hI.1.fst,hI.2.fst⟩
    have hfi : IntervalIntegrable (fun s => V s • F s-B (F s)) volume 0 t :=
      ⟨hI.1.snd,hI.2.snd⟩
    change (F t,G t)=(F 0,G 0)+∫ s in (0:ℝ)..t, (G s,V s • F s-B (F s))
    rw [intervalIntegral_pair hgi hfi]
    exact Prod.ext (hF t ht) (hG t ht)
  have hLY (t : ℝ) (ht : 0≤t) :
      L (Y t)=(0:H×H)+∫ s in (0:ℝ)..t, A s (L (Y s)) := by
    rw [hY t ht,map_add,← L.intervalIntegral_comp_comm (hInt t ht)]
    have hinit : L (Y 0)=0 := Prod.ext hQF hQG
    rw [hinit]
    congr 1
    apply intervalIntegral.integral_congr
    exact fun s _ => hLA s (Y s)
  have hz (t : ℝ) (_ht : 0≤t) : (0:H×H)=0+∫ s in (0:ℝ)..t, A s 0 := by
    simp only [map_zero,intervalIntegral.integral_zero,add_zero]
  have heqAll := IntegralODE.eqOn_of_integral_eq_on_Ici
    (by positivity : 0≤1+(V.bound:ℝ)+|V 0|+‖B.restrictScalars ℝ‖) A
    (secondOrderCoefficient_aestronglyMeasurable V (B.restrictScalars ℝ))
    (secondOrderCoefficient_ae_bound V (B.restrictScalars ℝ)) (0:H×H)
    (fun s => L (Y s)) (fun _ => 0)
    (L.continuous.comp_continuousOn (hFc.prodMk hGc)) continuousOn_const hLY hz
  have heq : L (Y x)=0 := heqAll hx
  exact ⟨congrArg Prod.fst heq,congrArg Prod.snd heq⟩
end ACInstability.Spectral
