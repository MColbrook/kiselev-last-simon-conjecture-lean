/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Spectral.MeasurableOperatorTransfer
public import ACInstability.Spectral.CompactTransfer
public import ACInstability.Spectral.BandIntegral

/-! Genuine measurable-coefficient fundamental matrices over continuous
energy functions, mapped into the actual spectral Borel calculus. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Matrix Matrix.Norms.Operator LinearPMap

namespace ACInstability.Spectral
open ACInstability.Continuum

def generalCompactTransfer (V : BoundedRealPotential) (R x : ℝ) :
    AlgebraMat C(Icc (-R) R,ℂ) :=
  GeneralTransfer.algebraTransfer V (CayleyRealization.bandEnergyCoordinate R) x

theorem generalCompactTransfer_apply (V : BoundedRealPotential) (R x : ℝ)
    (hx : 0≤x) (E : Icc (-R) R) (i j : Fin 2) :
    generalCompactTransfer V R x i j E=
      GeneralTransfer.algebraTransfer V (E.1:ℂ) x i j := by
  have h := GeneralTransfer.map_algebraTransfer (ContinuousMap.evalAlgHom ℝ ℂ E)
    (by exact continuous_eval_const E) V (CayleyRealization.bandEnergyCoordinate R) x hx
  have hh := congrArg (fun M : AlgebraMat ℂ => M i j) h
  simpa only [generalCompactTransfer,AlgHom.mapMatrix_apply,Matrix.map_apply,
    ContinuousMap.evalAlgHom_apply,CayleyRealization.bandEnergyCoordinate,
    ContinuousMap.coe_mk] using hh

theorem general_transfer_complex_entry_continuousOn (V : BoundedRealPotential)
    (x : ℝ) (hx : 0≤x) (R : ℝ) (i j : Fin 2) :
    ContinuousOn (fun E : ℝ => GeneralTransfer.algebraTransfer V (E:ℂ) x i j) (Icc (-R) R) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (fun E : Icc (-R) R => GeneralTransfer.algebraTransfer V (E.1:ℂ) x i j)=
      (generalCompactTransfer V R x i j : Icc (-R) R→ℂ) :=
    funext (fun E => (generalCompactTransfer_apply V R x hx E i j).symm)
  change Continuous (fun E : Icc (-R) R => GeneralTransfer.algebraTransfer V (E.1:ℂ) x i j)
  rw [he]
  exact (generalCompactTransfer V R x i j).continuous

theorem general_transfer_complex_entry_continuous (V : BoundedRealPotential)
    (x : ℝ) (hx : 0≤x) (i j : Fin 2) :
    Continuous (fun E : ℝ => GeneralTransfer.algebraTransfer V (E:ℂ) x i j) := by
  apply continuous_iff_continuousAt.mpr
  intro E
  let R := |E|+1
  exact (general_transfer_complex_entry_continuousOn V x hx R i j).continuousAt
    (Icc_mem_nhds (by dsimp [R]; linarith [neg_abs_le E])
      (by dsimp [R]; linarith [le_abs_self E]))

theorem general_transfer_complex_real_entry (V : BoundedRealPotential)
    (E x : ℝ) (hx : 0≤x) (i j : Fin 2) :
    GeneralTransfer.algebraTransfer V (E:ℂ) x i j=(GeneralTransfer.transfer V E x i j:ℂ) := by
  have h := GeneralTransfer.map_algebraTransfer (Algebra.ofId ℝ ℂ)
    Complex.continuous_ofReal V E x hx
  have he := congrArg (fun M : AlgebraMat ℂ => M i j) h
  change (GeneralTransfer.transfer V E x i j:ℂ)=
    GeneralTransfer.algebraTransfer V (E:ℂ) x i j at he
  exact he.symm

theorem general_transfer_entry_continuous (V : BoundedRealPotential)
    (x : ℝ) (hx : 0≤x) (i j : Fin 2) :
    Continuous (fun E : ℝ => GeneralTransfer.transfer V E x i j) := by
  have he : (fun E : ℝ => GeneralTransfer.transfer V E x i j)=
      (fun E : ℝ => (GeneralTransfer.algebraTransfer V (E:ℂ) x i j).re) := by
    funext E
    rw [general_transfer_complex_real_entry V E x hx i j,Complex.ofReal_re]
  rw [he]
  exact Complex.continuous_re.comp (general_transfer_complex_entry_continuous V x hx i j)

theorem general_transfer_energy_continuous (V : BoundedRealPotential)
    (x : ℝ) (hx : 0≤x) : Continuous (fun E : ℝ => GeneralTransfer.transfer V E x) := by
  apply continuous_matrix
  exact general_transfer_entry_continuous V x hx

theorem general_transfer_entry_norm_sq (V : BoundedRealPotential)
    (E x : ℝ) (hx : 0≤x) (i j : Fin 2) :
    ‖GeneralTransfer.algebraTransfer V (E:ℂ) x i j‖^2=(GeneralTransfer.transfer V E x i j)^2 := by
  rw [general_transfer_complex_real_entry V E x hx i j,Complex.norm_real,Real.norm_eq_abs,sq_abs]

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
variable {A : H→ₗ.[ℂ]H} (C : CayleyRealization A)

local instance generalCompactOperatorAlgebra : NormedAlgebra ℝ (H→L[ℝ]H) :=
  .restrictScalars ℝ ℝ (H→L[ℝ]H)

def generalRealOperatorHom : (H→L[ℂ]H)→ₐ[ℝ](H→L[ℝ]H) where
  toFun T := T.restrictScalars ℝ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    ext u
    simp

omit [CompleteSpace H] in
theorem generalRealOperatorHom_continuous : Continuous (generalRealOperatorHom (H:=H)) :=
  (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).continuous

theorem generalCompactTransfer_borel (V : BoundedRealPotential)
    (R : ℝ) (hR : 0≤R) (x : ℝ) (hx : 0≤x) :
    (generalRealOperatorHom.comp ((C.bandBorelHom R hR).restrictScalars ℝ)).mapMatrix
      (generalCompactTransfer V R x)=
      GeneralTransfer.algebraTransfer V ((C.bandOperator R hR).restrictScalars ℝ) x := by
  let f := generalRealOperatorHom.comp ((C.bandBorelHom R hR).restrictScalars ℝ)
  have hf : Continuous f := generalRealOperatorHom_continuous.comp (C.bandBorelHom_continuous R hR)
  have he : f (CayleyRealization.bandEnergyCoordinate R)=
      (C.bandOperator R hR).restrictScalars ℝ :=
    congrArg generalRealOperatorHom (C.bandBorelHom_coordinate R hR)
  exact (GeneralTransfer.map_algebraTransfer f hf V _ x hx).trans (by rw [he])

theorem generalOperatorTransfer_entry_eq_borel (V : BoundedRealPotential)
    (R : ℝ) (hR : 0≤R) (x : ℝ) (hx : 0≤x) (i j : Fin 2) :
    GeneralTransfer.algebraTransfer V ((C.bandOperator R hR).restrictScalars ℝ) x i j=
      (C.bandBorelHom R hR (generalCompactTransfer V R x i j)).restrictScalars ℝ := by
  exact (congrArg (fun M : AlgebraMat (H→L[ℝ]H) => M i j)
    (generalCompactTransfer_borel C V R hR x hx)).symm

end Hilbert
end ACInstability.Spectral

namespace ACInstability.Continuum.CayleyRealization
open ACInstability.Spectral
variable {boundary : LeftBoundary} {V : BoundedRealPotential}
  (C : CayleyRealization (schrodinger boundary V))

theorem band_pair_eq_general_borel_transfer
    (R : ℝ) (hR : 0≤R) (x : ℝ) (hx : 0≤x) :
    (C.bandEvaluationVectorReal R hR x,C.bandDerivativeVectorReal R hR x)=
      (C.bandBorelHom R hR (generalCompactTransfer V R x 0 0) (C.bandEvaluationVectorReal R hR 0)+
        C.bandBorelHom R hR (generalCompactTransfer V R x 0 1) (C.bandDerivativeVectorReal R hR 0),
       C.bandBorelHom R hR (generalCompactTransfer V R x 1 0) (C.bandEvaluationVectorReal R hR 0)+
        C.bandBorelHom R hR (generalCompactTransfer V R x 1 1) (C.bandDerivativeVectorReal R hR 0)) := by
  have hh := pair_eq_general_operator_transfer V ((C.bandOperator R hR).restrictScalars ℝ)
    (C.bandEvaluationVectorReal R hR) (C.bandDerivativeVectorReal R hR)
    (C.bandEvaluationVectorReal_continuous R hR).continuousOn
    (C.bandDerivativeVectorReal_continuous R hR).continuousOn
    (C.bandEvaluationVectorReal_integral R hR) (C.bandDerivativeVectorReal_integral R hR) x hx
  simpa only [operatorMatrix_apply,generalOperatorTransfer_entry_eq_borel C V R hR x hx,
    ContinuousLinearMap.coe_restrictScalars'] using hh
end ACInstability.Continuum.CayleyRealization
