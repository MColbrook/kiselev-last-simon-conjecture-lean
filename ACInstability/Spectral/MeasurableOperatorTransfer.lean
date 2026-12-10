/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.GeneralTransfer
public import ACInstability.Spectral.ProjectedIntegral
public import ACInstability.Spectral.OperatorTransfer

/-! The actual measurable-coefficient matrix fundamental acts as the
unique vector Schrodinger integral solution. This is a genuine intertwining
of two proved Banach-space IVPs, with no transfer formula assumed. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.Operator

namespace ACInstability.Spectral
open ACInstability.Continuum
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

local instance measurableOperatorAlgebra : NormedAlgebra ℝ (H→L[ℝ]H) :=
  .restrictScalars ℝ ℝ (H→L[ℝ]H)

local instance measurableMatrixComplete : CompleteSpace (AlgebraMat (H→L[ℝ]H)) := by
  let := PiLp.pseudoMetricSpaceToPi 1 (fun _ : Fin 2 => H→L[ℝ]H)
  exact inferInstanceAs (CompleteSpace (Fin 2→Fin 2→(H→L[ℝ]H)))

/- The existing constant-cell module's algebra map has an opaque imported
body. This exposed version reuses its checked elementary matrix proof. -/
def generalOperatorMatrixHom :
    AlgebraMat (H→L[ℝ]H)→ₐ[ℝ]((H×H)→L[ℝ](H×H)) where
  toFun := operatorMatrix
  map_zero' := by ext u <;> simp [operatorMatrix_apply]
  map_add' M N := by ext u <;> simp [operatorMatrix_apply]
  map_one' := by ext u <;> simp [operatorMatrix_apply]
  map_mul' M N := by
    ext u <;> simp [operatorMatrix_apply,Matrix.mul_apply,Fin.sum_univ_two]
  commutes' r := by
    ext u <;> simp [operatorMatrix_apply,Matrix.algebraMap_matrix_apply]

omit [CompleteSpace H] in
theorem generalOperatorMatrixHom_continuous :
    Continuous (generalOperatorMatrixHom (H:=H)) := by
  change Continuous (fun M : AlgebraMat (H→L[ℝ]H) => operatorMatrix M)
  unfold operatorMatrix
  have hrow : Continuous (fun M : AlgebraMat (H→L[ℝ]H) =>
      ((M 0 0).comp (ContinuousLinearMap.fst ℝ H H)+
        (M 0 1).comp (ContinuousLinearMap.snd ℝ H H),
       (M 1 0).comp (ContinuousLinearMap.fst ℝ H H)+
        (M 1 1).comp (ContinuousLinearMap.snd ℝ H H))) := by fun_prop
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp hrow

def matrixAction (u : H×H) : AlgebraMat (H→L[ℝ]H)→L[ℝ](H×H) :=
  (ContinuousLinearMap.apply ℝ (H×H) u).comp
    ⟨generalOperatorMatrixHom.toLinearMap,generalOperatorMatrixHom_continuous⟩

theorem matrixAction_apply (u : H×H) (M : AlgebraMat (H→L[ℝ]H)) :
    matrixAction u M=operatorMatrix M u := rfl

theorem matrixAction_one (u : H×H) : matrixAction u 1=u := by
  simp [matrixAction_apply,operatorMatrix_apply]

theorem matrixAction_generator (u : H×H) (v : ℝ) (B : H→L[ℝ]H)
    (M : AlgebraMat (H→L[ℝ]H)) :
    matrixAction u (GeneralTransfer.generator v B*M)=
      secondOrderCoefficient v B (matrixAction u M) := by
  have hh := congrArg (fun T : (H×H)→L[ℝ](H×H) => T u)
    ((generalOperatorMatrixHom (H:=H)).map_mul (GeneralTransfer.generator v B) M)
  change operatorMatrix (GeneralTransfer.generator v B*M) u=
    operatorMatrix (GeneralTransfer.generator v B) (operatorMatrix M u) at hh
  have he : GeneralTransfer.generator v B=algebraGenerator (algebraMap ℝ (H→L[ℝ]H) v) B := rfl
  rw [he] at hh
  change operatorMatrix (algebraGenerator (algebraMap ℝ (H→L[ℝ]H) v) B*M) u=
    companionOperator v B (operatorMatrix M u) at hh
  simpa only [matrixAction_apply,he,companionOperator_apply,secondOrderCoefficient_apply] using hh

theorem pair_integral_eq (V : BoundedRealPotential) (B : H→L[ℝ]H)
    (F G : ℝ→H) (hFc : ContinuousOn F (Ici (0:ℝ))) (hGc : ContinuousOn G (Ici (0:ℝ)))
    (hF : ∀ x : ℝ, 0≤x → F x=F 0+∫ s in (0:ℝ)..x, G s)
    (hG : ∀ x : ℝ, 0≤x → G x=G 0+∫ s in (0:ℝ)..x, (V s • F s-B (F s)))
    (t : ℝ) (ht : 0≤t) :
    (F t,G t)=(F 0,G 0)+∫ s in (0:ℝ)..t,
      secondOrderCoefficient (V s) B (F s,G s) := by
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
  simp only [secondOrderCoefficient_apply]
  rw [intervalIntegral_pair hgi hfi]
  exact Prod.ext (hF t ht) (hG t ht)

theorem pair_eq_general_operator_transfer (V : BoundedRealPotential) (B : H→L[ℝ]H)
    (F G : ℝ→H) (hFc : ContinuousOn F (Ici (0:ℝ))) (hGc : ContinuousOn G (Ici (0:ℝ)))
    (hF : ∀ x : ℝ, 0≤x → F x=F 0+∫ s in (0:ℝ)..x, G s)
    (hG : ∀ x : ℝ, 0≤x → G x=G 0+∫ s in (0:ℝ)..x, (V s • F s-B (F s)))
    (x : ℝ) (hx : 0≤x) :
    (F x,G x)=operatorMatrix (GeneralTransfer.algebraTransfer V B x) (F 0,G 0) := by
  let A : ℝ→(H×H)→L[ℝ](H×H) := fun s => secondOrderCoefficient (V s) B
  have hM : 0≤1+(V.bound:ℝ)+|V 0|+‖B‖ := by positivity
  have hA := secondOrderCoefficient_aestronglyMeasurable V B
  have hAM := secondOrderCoefficient_ae_bound V B
  have hY := IntegralODE.halfLineSolution_unique hM A hA hAM (F 0,G 0)
    (fun s => (F s,G s)) (hFc.prodMk hGc) (pair_integral_eq V B F G hFc hGc hF hG)
  have hm := IntegralODE.halfLineSolution_map
    (GeneralTransfer.coefficientBound_nonneg V B) hM
    (GeneralTransfer.coefficient V B) A
    (GeneralTransfer.coefficient_aestronglyMeasurable V B)
    (GeneralTransfer.coefficient_ae_bound V B) hA hAM (matrixAction (F 0,G 0))
    (fun s _ M => matrixAction_generator (F 0,G 0) (V s) B M) 1 x hx
  rw [matrixAction_one] at hm
  have hm' : operatorMatrix (GeneralTransfer.algebraTransfer V B x) (F 0,G 0)=
      IntegralODE.halfLineSolution hM A hA hAM (F 0,G 0) x := by
    simpa only [GeneralTransfer.algebraTransfer,matrixAction_apply] using hm
  exact (hY hx).trans hm'.symm
end ACInstability.Spectral
