module
public import ACInstability.Spectral.OperatorTransfer
public import ACInstability.Spectral.BandBorelHom

/-! Continuous scalar transfer functions on a compact energy band, and
their image under the genuine spectral Borel algebra homomorphism. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Matrix Matrix.Norms.Operator LinearPMap
namespace ACInstability.Spectral

@[expose] def compactTransfer (v : ℕ→ℝ) (R x : ℝ) :
    AlgebraMat C(Icc (-R) R,ℂ) :=
  algebraTransfer (fun n => ContinuousMap.const (Icc (-R) R) (v n:ℂ))
    (Continuum.CayleyRealization.bandEnergyCoordinate R) x

theorem compactTransfer_apply (v : ℕ→ℝ) (R x : ℝ) (E : Icc (-R) R) (i j : Fin 2) :
    compactTransfer v R x i j E=
      ContinuumTransfer.transfer (fun n => (v n:ℂ)) (E.1:ℂ) x i j := by
  have h := map_algebraTransfer (ContinuousMap.evalAlgHom ℝ ℂ E)
    (by exact continuous_eval_const E)
    (fun n => ContinuousMap.const (Icc (-R) R) (v n:ℂ))
    (Continuum.CayleyRealization.bandEnergyCoordinate R) x
  have hh := congrArg (fun M : AlgebraMat ℂ => M i j) h
  simpa only [compactTransfer,AlgHom.mapMatrix_apply,Matrix.map_apply,ContinuousMap.evalAlgHom_apply,
    ContinuousMap.const_apply,Continuum.CayleyRealization.bandEnergyCoordinate,
    ContinuousMap.coe_mk,algebraTransfer_complex] using hh

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
variable {A : H→ₗ.[ℂ]H} (C : Continuum.CayleyRealization A)

local instance compactOperatorNormedAlgebraComplexRat : NormedAlgebra ℚ (H→L[ℂ]H) :=
  .restrictScalars ℚ ℂ (H→L[ℂ]H)

local instance compactOperatorNormedAlgebraComplexReal : NormedAlgebra ℝ (H→L[ℂ]H) :=
  .restrictScalars ℝ ℂ (H→L[ℂ]H)

local instance compactOperatorNormedAlgebraRealRat : NormedAlgebra ℚ (H→L[ℝ]H) :=
  .restrictScalars ℚ ℝ (H→L[ℝ]H)

def realOperatorHom : (H→L[ℂ]H)→ₐ[ℝ](H→L[ℝ]H) where
  toFun T := T.restrictScalars ℝ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    ext u
    simp [algebraMap_smul]

theorem realOperatorHom_continuous : Continuous (realOperatorHom (H:=H)) :=
  (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).continuous

theorem compactTransfer_borel (v : ℕ→ℝ) (R : ℝ) (hR : 0≤R) (x : ℝ) :
    (realOperatorHom.comp ((C.bandBorelHom R hR).restrictScalars ℝ)).mapMatrix
      (compactTransfer v R x)=
      algebraTransfer (fun n => algebraMap ℝ (H→L[ℝ]H) (v n))
        ((C.bandOperator R hR).restrictScalars ℝ) x := by
  let f := realOperatorHom.comp ((C.bandBorelHom R hR).restrictScalars ℝ)
  have hf : Continuous f := realOperatorHom_continuous.comp (C.bandBorelHom_continuous R hR)
  have hv : (fun n => f (ContinuousMap.const (Icc (-R) R) (v n:ℂ)))=
      (fun n => algebraMap ℝ (H→L[ℝ]H) (v n)) := by
    funext n
    exact f.commutes (v n)
  have he : f (Continuum.CayleyRealization.bandEnergyCoordinate R)=
      (C.bandOperator R hR).restrictScalars ℝ :=
    congrArg realOperatorHom (C.bandBorelHom_coordinate R hR)
  exact (map_algebraTransfer f hf _ _ x).trans (by rw [hv,he])

theorem operatorTransfer_entry_eq_borel (v : ℕ→ℝ) (R : ℝ) (hR : 0≤R)
    (x : ℝ) (i j : Fin 2) :
    algebraTransfer (fun n => algebraMap ℝ (H→L[ℝ]H) (v n))
        ((C.bandOperator R hR).restrictScalars ℝ) x i j=
      (C.bandBorelHom R hR (compactTransfer v R x i j)).restrictScalars ℝ := by
  exact (congrArg (fun M : AlgebraMat (H→L[ℝ]H) => M i j)
    (compactTransfer_borel C v R hR x)).symm

theorem pair_eq_borel_transfer (v : ℕ→ℝ) (R : ℝ) (hR : 0≤R)
    (F G : ℝ→H)
    (hFc : ContinuousOn F (Ici (0:ℝ))) (hGc : ContinuousOn G (Ici (0:ℝ)))
    (hF : ∀ n : ℕ, ∀ s∈Ioo (n:ℝ) (n+1), HasDerivAt F (G s) s)
    (hG : ∀ n : ℕ, ∀ s∈Ioo (n:ℝ) (n+1),
      HasDerivAt G (v n • F s-C.bandOperator R hR (F s)) s)
    (x : ℝ) (hx : 0≤x) :
    (F x,G x)=
      (C.bandBorelHom R hR (compactTransfer v R x 0 0) (F 0)+
        C.bandBorelHom R hR (compactTransfer v R x 0 1) (G 0),
       C.bandBorelHom R hR (compactTransfer v R x 1 0) (F 0)+
        C.bandBorelHom R hR (compactTransfer v R x 1 1) (G 0)) := by
  have hh := pair_eq_operator_transfer v ((C.bandOperator R hR).restrictScalars ℝ)
    F G hFc hGc hF hG x hx
  simpa only [operatorMatrix_apply,operatorTransfer_entry_eq_borel C v R hR,
    ContinuousLinearMap.coe_restrictScalars'] using hh

end Hilbert
end ACInstability.Spectral
