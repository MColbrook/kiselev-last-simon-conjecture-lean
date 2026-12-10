/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.GeneralTransferRegularity
public import ACInstability.Continuum.ACFTC
public import ACInstability.Continuum.IntegralGronwall
public import ACInstability.Spectral.MeasurableCompactTransfer
public import ACInstability.Spectral.Duhamel

/-! The interaction equation for genuine measurable-coefficient continuum
transfers. The potential cancels in its derivative. Its remaining forcing is
continuous, so the Banach-valued absolutely-continuous FTC gives a true
integral equation to which integral Gronwall applies. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator
namespace ACInstability.Spectral
open ACInstability.GeneralTransfer

local instance measurableInteractionComplete : CompleteSpace (Mat ℂ) := by
  let := PiLp.pseudoMetricSpaceToPi 1 (fun _ : Fin 2 => ℂ)
  exact inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → ℂ))

def measurableInteraction (V : Continuum.BoundedRealPotential) (e z : ℂ) (t : ℝ) : Mat ℂ :=
  (GeneralTransfer.algebraTransfer V e t).adjugate*GeneralTransfer.algebraTransfer V z t

def energyIncrement (e z : ℂ) : Mat ℂ := !![0,0;e-z,0]

def measurableInteractionForcing (V : Continuum.BoundedRealPotential)
    (e z : ℂ) (t : ℝ) : Mat ℂ :=
  (GeneralTransfer.algebraTransfer V e t).adjugate*energyIncrement e z*GeneralTransfer.algebraTransfer V z t

theorem measurableInteraction_zero (V : Continuum.BoundedRealPotential) (e z : ℂ) :
    measurableInteraction V e z 0=1 := by
  simp [measurableInteraction,algebraTransfer_zero]

theorem measurableInteraction_recover (V : Continuum.BoundedRealPotential)
    (e z : ℂ) (t : ℝ) (ht : 0≤t) :
    GeneralTransfer.algebraTransfer V e t*measurableInteraction V e z t=GeneralTransfer.algebraTransfer V z t := by
  rw [measurableInteraction,← mul_assoc,Matrix.mul_adjugate,algebraTransfer_det V e t ht]
  simp

theorem measurableInteraction_entry_ac (V : Continuum.BoundedRealPotential)
    (e z : ℂ) (R : ℝ) (hR : 0≤R) (i j : Fin 2) :
    AbsolutelyContinuousOnInterval (fun t => measurableInteraction V e z t i j) 0 R := by
  have hr := algebraTransfer_entry_absolutelyContinuous V e R hR
  have hz := algebraTransfer_entry_absolutelyContinuous V z R hR
  fin_cases i <;> fin_cases j
  · convert ((hr 1 1).smul (hz 0 0)).sub ((hr 0 1).smul (hz 1 0)) using 1
    ext t
    simp [measurableInteraction,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.vecMul,dotProduct,smul_eq_mul]
    ring
  · convert ((hr 1 1).smul (hz 0 1)).sub ((hr 0 1).smul (hz 1 1)) using 1
    ext t
    simp [measurableInteraction,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.vecMul,dotProduct,smul_eq_mul]
    ring
  · convert ((hr 0 0).smul (hz 1 0)).sub ((hr 1 0).smul (hz 0 0)) using 1
    ext t
    simp [measurableInteraction,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.vecMul,dotProduct,smul_eq_mul]
    ring
  · convert ((hr 0 0).smul (hz 1 1)).sub ((hr 1 0).smul (hz 0 1)) using 1
    ext t
    simp [measurableInteraction,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.vecMul,dotProduct,smul_eq_mul]
    ring

theorem measurableInteraction_entry_derivative (V : Continuum.BoundedRealPotential)
    (e z : ℂ) (x : ℝ)
    (hr : HasDerivAt (GeneralTransfer.algebraTransfer V e) (generator (V x) e*GeneralTransfer.algebraTransfer V e x) x)
    (hz : HasDerivAt (GeneralTransfer.algebraTransfer V z) (generator (V x) z*GeneralTransfer.algebraTransfer V z x) x)
    (i j : Fin 2) :
    HasDerivAt (fun t => measurableInteraction V e z t i j)
      (measurableInteractionForcing V e z x i j) x := by
  have hR (a b : Fin 2) := (entryCLM (𝕜:=ℂ) a b).hasFDerivAt.comp_hasDerivAt x hr
  have hZ (a b : Fin 2) := (entryCLM (𝕜:=ℂ) a b).hasFDerivAt.comp_hasDerivAt x hz
  fin_cases i <;> fin_cases j
  · convert ((hR 1 1).mul (hZ 0 0)).sub ((hR 0 1).mul (hZ 1 0)) using 1
    · ext t
      simp [measurableInteraction,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.vecMul,dotProduct,smul_eq_mul,entryCLM]
      ring
    · simp [measurableInteractionForcing,energyIncrement,Matrix.adjugate_fin_two,
        Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct,generator,entryCLM]
      ring
  · convert ((hR 1 1).mul (hZ 0 1)).sub ((hR 0 1).mul (hZ 1 1)) using 1
    · ext t
      simp [measurableInteraction,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.vecMul,dotProduct,smul_eq_mul,entryCLM]
      ring
    · simp [measurableInteractionForcing,energyIncrement,Matrix.adjugate_fin_two,
        Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct,generator,entryCLM]
      ring
  · convert ((hR 0 0).mul (hZ 1 0)).sub ((hR 1 0).mul (hZ 0 0)) using 1
    · ext t
      simp [measurableInteraction,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.vecMul,dotProduct,smul_eq_mul,entryCLM]
      ring
    · simp [measurableInteractionForcing,energyIncrement,Matrix.adjugate_fin_two,
        Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct,generator,entryCLM]
      ring
  · convert ((hR 0 0).mul (hZ 1 1)).sub ((hR 1 0).mul (hZ 0 1)) using 1
    · ext t
      simp [measurableInteraction,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.vecMul,dotProduct,smul_eq_mul,entryCLM]
      ring
    · simp [measurableInteractionForcing,energyIncrement,Matrix.adjugate_fin_two,
        Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct,generator,entryCLM]
      ring

theorem measurableInteractionForcing_continuousOn (V : Continuum.BoundedRealPotential)
    (e z : ℂ) : ContinuousOn (measurableInteractionForcing V e z) (Ici (0:ℝ)) := by
  unfold measurableInteractionForcing
  have hr := algebraTransfer_continuousOn V e
  have hz := algebraTransfer_continuousOn V z
  have ha : ContinuousOn (fun t => (GeneralTransfer.algebraTransfer V e t).adjugate) (Ici (0:ℝ)) := by
    exact continuous_id.matrix_adjugate.comp_continuousOn hr
  exact (ha.mul continuousOn_const).mul hz

theorem measurableInteraction_continuousOn (V : Continuum.BoundedRealPotential)
    (e z : ℂ) : ContinuousOn (measurableInteraction V e z) (Ici (0:ℝ)) := by
  exact (continuous_id.matrix_adjugate.comp_continuousOn
    (algebraTransfer_continuousOn V e)).mul (algebraTransfer_continuousOn V z)

theorem measurableInteraction_integral_eq (V : Continuum.BoundedRealPotential)
    (e z : ℂ) (x : ℝ) (hx : 0≤x) :
    measurableInteraction V e z x=1+∫ s in 0..x,measurableInteractionForcing V e z s := by
  have hsub : Icc (0:ℝ) x⊆Ici (0:ℝ) := fun _ hs => hs.1
  have hfc := (measurableInteractionForcing_continuousOn V e z).mono hsub
  have hfi : IntervalIntegrable (measurableInteractionForcing V e z) volume 0 x :=
    hfc.intervalIntegrable_of_Icc hx
  ext i j
  have hderiv : ∀ᵐ t : ℝ, t∈Icc (0:ℝ) x →
      HasDerivAt (fun s => measurableInteraction V e z s i j)
        (measurableInteractionForcing V e z t i j) t := by
    filter_upwards [algebraTransfer_hasDerivAt_ae V e,algebraTransfer_hasDerivAt_ae V z,
      volume.ae_ne (0:ℝ)] with t hr hz ht0 htx
    have htp : 0<t := lt_of_le_of_ne htx.1 (Ne.symm ht0)
    exact measurableInteraction_entry_derivative V e z t (hr htp) (hz htp) i j
  have hentryc : ContinuousOn (fun s => measurableInteractionForcing V e z s i j)
      (Icc (0:ℝ) x) :=
    (entryCLM (𝕜:=ℂ) i j).continuous.comp_continuousOn hfc
  have hftc := IntegralODE.integral_eq_sub_of_ac_hasDerivAt_ae_continuous hx
    (fun s => measurableInteraction V e z s i j)
    (fun s => measurableInteractionForcing V e z s i j)
    (measurableInteraction_entry_ac V e z x hx i j) hentryc hderiv
  have hentryInt : (∫ s in 0..x,measurableInteractionForcing V e z s) i j=
      ∫ s in 0..x,measurableInteractionForcing V e z s i j :=
    ((entryCLM (𝕜:=ℂ) i j).intervalIntegral_comp_comm hfi).symm
  change measurableInteraction V e z x i j=(1:Mat ℂ) i j+_
  rw [hentryInt,hftc,measurableInteraction_zero]
  abel

theorem energyIncrement_norm (e z : ℂ) : ‖energyIncrement e z‖=‖e-z‖ := by
  rw [matrix_norm_fin_two]
  change max (‖(0:ℂ)‖+‖(0:ℂ)‖) (‖e-z‖+‖(0:ℂ)‖)=_
  simp

theorem measurableInteractionForcing_norm_le (V : Continuum.BoundedRealPotential)
    (e z : ℂ) (C : ℝ) (hC : 0≤C)
    (hR : ∀ t : ℝ, 0≤t → ‖GeneralTransfer.algebraTransfer V e t‖≤C)
    (hRinv : ∀ t : ℝ, 0≤t → ‖(GeneralTransfer.algebraTransfer V e t).adjugate‖≤C)
    (t : ℝ) (ht : 0≤t) :
    ‖measurableInteractionForcing V e z t‖≤
      (C^2*‖e-z‖)*‖measurableInteraction V e z t‖ := by
  have heq : measurableInteractionForcing V e z t=
      ((GeneralTransfer.algebraTransfer V e t).adjugate*energyIncrement e z*GeneralTransfer.algebraTransfer V e t)*
        measurableInteraction V e z t := by
    rw [measurableInteractionForcing,mul_assoc,mul_assoc,measurableInteraction_recover V e z t ht]
    exact (mul_assoc _ _ _).symm
  rw [heq]
  calc
    _≤‖(GeneralTransfer.algebraTransfer V e t).adjugate*energyIncrement e z*GeneralTransfer.algebraTransfer V e t‖*
        ‖measurableInteraction V e z t‖ := norm_mul_le _ _
    _≤(‖(GeneralTransfer.algebraTransfer V e t).adjugate‖*‖energyIncrement e z‖*‖GeneralTransfer.algebraTransfer V e t‖)*
        ‖measurableInteraction V e z t‖ := by
      gcongr
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _≤(C*‖energyIncrement e z‖*C)*‖measurableInteraction V e z t‖ := by
      gcongr
      · exact hRinv t ht
      · exact hR t ht
    _=(C^2*‖e-z‖)*‖measurableInteraction V e z t‖ := by rw [energyIncrement_norm];ring

theorem measurableInteraction_norm_le_exp (V : Continuum.BoundedRealPotential)
    (e z : ℂ) (C : ℝ) (hC : 0≤C)
    (hR : ∀ t : ℝ, 0≤t → ‖GeneralTransfer.algebraTransfer V e t‖≤C)
    (hRinv : ∀ t : ℝ, 0≤t → ‖(GeneralTransfer.algebraTransfer V e t).adjugate‖≤C)
    (x : ℝ) (hx : 0≤x) :
    ‖measurableInteraction V e z x‖≤Real.exp (C^2*‖e-z‖*x) := by
  let K := C^2*‖e-z‖
  have hK : 0≤K := by positivity
  have hineq (t : ℝ) (ht : t∈Icc (0:ℝ) x) :
      ‖measurableInteraction V e z t‖≤1+K*(∫ s in 0..t,‖measurableInteraction V e z s‖) := by
    have hcont := (measurableInteraction_continuousOn V e z).norm.mono
      (show Icc (0:ℝ) t⊆Ici (0:ℝ) from fun _ hs => hs.1)
    have hint : IntervalIntegrable (fun s => K*‖measurableInteraction V e z s‖) volume 0 t :=
      (continuousOn_const.mul hcont).intervalIntegrable_of_Icc ht.1
    have hb : ∀ᵐ s : ℝ, s∈Ioc (0:ℝ) t →
        ‖measurableInteractionForcing V e z s‖≤K*‖measurableInteraction V e z s‖ := by
      filter_upwards with s hs
      exact measurableInteractionForcing_norm_le V e z C hC hR hRinv s hs.1.le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht.1 hb hint
    rw [intervalIntegral.integral_const_mul] at hnorm
    rw [measurableInteraction_integral_eq V e z t ht.1]
    exact (norm_add_le _ _).trans (by rw [norm_one];linarith)
  have h := Continuum.norm_le_exp_of_integral_ineq_on_Icc
    (measurableInteraction V e z) 0 x 1 K hx
    ((measurableInteraction_continuousOn V e z).mono (fun _ hs => hs.1))
    (by norm_num) hK hineq x ⟨hx,le_rfl⟩
  simpa only [one_mul,sub_zero,K] using h
end ACInstability.Spectral
