module
public import ACInstability.Spectral.FunctionalTransfer
public import ACInstability.Continuum.OperatorODE
public import Mathlib.Analysis.Normed.Operator.Prod

/-! The two by two transfer matrix over bounded operators acts on the
actual product Banach space. This identifies the matrix exponential with
the unique vector-valued Schrödinger initial-value problem. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open NormedSpace Set
open scoped Matrix Matrix.Norms.Operator
namespace ACInstability.Spectral

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

local instance operatorNormedAlgebraRat : NormedAlgebra ℚ (H→L[ℝ]H) :=
  .restrictScalars ℚ ℝ (H→L[ℝ]H)

local instance operatorNormedAlgebraReal : NormedAlgebra ℝ (H→L[ℝ]H) :=
  .restrictScalars ℝ ℝ (H→L[ℝ]H)

local instance pairOperatorNormedAlgebraRat : NormedAlgebra ℚ ((H×H)→L[ℝ](H×H)) :=
  .restrictScalars ℚ ℝ ((H×H)→L[ℝ](H×H))

@[expose] def operatorMatrix (M : AlgebraMat (H→L[ℝ]H)) : (H×H)→L[ℝ](H×H) :=
  ((M 0 0).comp (ContinuousLinearMap.fst ℝ H H)+
    (M 0 1).comp (ContinuousLinearMap.snd ℝ H H)).prod
  ((M 1 0).comp (ContinuousLinearMap.fst ℝ H H)+
    (M 1 1).comp (ContinuousLinearMap.snd ℝ H H))

@[simp] theorem operatorMatrix_apply (M : AlgebraMat (H→L[ℝ]H)) (u : H×H) :
    operatorMatrix M u=(M 0 0 u.1+M 0 1 u.2,M 1 0 u.1+M 1 1 u.2) := rfl

def operatorMatrixHom : AlgebraMat (H→L[ℝ]H)→ₐ[ℝ]((H×H)→L[ℝ](H×H)) where
  toFun := operatorMatrix
  map_zero' := by ext u <;> simp [operatorMatrix_apply]
  map_add' M N := by ext u <;> simp [operatorMatrix_apply]
  map_one' := by ext u <;> simp [operatorMatrix_apply,Matrix.one_apply]
  map_mul' M N := by
    ext u <;> simp [operatorMatrix_apply,Matrix.mul_apply,Fin.sum_univ_two,
      ContinuousLinearMap.mul_apply,map_add] <;> abel
  commutes' r := by
    ext u <;> simp [operatorMatrix_apply,Matrix.algebraMap_matrix_apply]

theorem operatorMatrixHom_continuous : Continuous (operatorMatrixHom (H:=H)) := by
  change Continuous (fun M : AlgebraMat (H→L[ℝ]H) => operatorMatrix M)
  unfold operatorMatrix
  have hrow : Continuous (fun M : AlgebraMat (H→L[ℝ]H) =>
      ((M 0 0).comp (ContinuousLinearMap.fst ℝ H H)+
        (M 0 1).comp (ContinuousLinearMap.snd ℝ H H),
       (M 1 0).comp (ContinuousLinearMap.fst ℝ H H)+
        (M 1 1).comp (ContinuousLinearMap.snd ℝ H H))) := by fun_prop
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp hrow

@[expose] def companionOperator (v : ℝ) (B : H→L[ℝ]H) : (H×H)→L[ℝ](H×H) :=
  operatorMatrix (algebraGenerator (algebraMap ℝ (H→L[ℝ]H) v) B)

@[simp] theorem companionOperator_apply (v : ℝ) (B : H→L[ℝ]H) (u : H×H) :
    companionOperator v B u=(u.2,v • u.1-B u.1) := by
  simp [companionOperator,operatorMatrix_apply,algebraGenerator]

section Complete
variable [CompleteSpace H]

local instance operatorAlgebraMatComplete : CompleteSpace (AlgebraMat (H→L[ℝ]H)) := by
  letI := PiLp.pseudoMetricSpaceToPi 1 (fun _ : Fin 2 => H→L[ℝ]H)
  exact inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → (H→L[ℝ]H)))

theorem operatorMatrix_constantTransfer (v : ℝ) (B : H→L[ℝ]H) (t : ℝ) :
    operatorMatrix (algebraConstantTransfer (algebraMap ℝ (H→L[ℝ]H) v) B t)=
      exp (t • companionOperator v B) := by
  change operatorMatrixHom (algebraConstantTransfer (algebraMap ℝ (H→L[ℝ]H) v) B t)=_
  rw [algebraConstantTransfer,NormedSpace.map_exp (operatorMatrixHom (H:=H))
    (operatorMatrixHom_continuous (H:=H)),
    map_smul]
  rfl

theorem pair_eq_operator_transfer_on_cell (v : ℝ) (B : H→L[ℝ]H)
    (F G : ℝ→H) (a b : ℝ)
    (hFc : ContinuousOn F (Icc a b)) (hGc : ContinuousOn G (Icc a b))
    (hF : ∀ s∈Ioo a b, HasDerivAt F (G s) s)
    (hG : ∀ s∈Ioo a b, HasDerivAt G (v • F s-B (F s)) s)
    (x : ℝ) (hx : x∈Icc a b) :
    (F x,G x)=operatorMatrix
      (algebraConstantTransfer (algebraMap ℝ (H→L[ℝ]H) v) B (x-a)) (F a,G a) := by
  rw [operatorMatrix_constantTransfer]
  exact Continuum.eq_exp_of_ode_on_Icc
    (companionOperator v B) (fun s => (F s,G s)) a b
    (hFc.prodMk hGc)
    (fun s hs => by simpa only [companionOperator_apply] using (hF s hs).prodMk (hG s hs)) x hx

theorem pair_eq_operator_endpointTransfer (v : ℕ→ℝ) (B : H→L[ℝ]H)
    (F G : ℝ→H)
    (hFc : ContinuousOn F (Ici (0:ℝ))) (hGc : ContinuousOn G (Ici (0:ℝ)))
    (hF : ∀ n : ℕ, ∀ s∈Ioo (n:ℝ) (n+1), HasDerivAt F (G s) s)
    (hG : ∀ n : ℕ, ∀ s∈Ioo (n:ℝ) (n+1), HasDerivAt G (v n • F s-B (F s)) s)
    (n : ℕ) :
    (F n,G n)=operatorMatrix (algebraEndpointTransfer
      (fun k => algebraMap ℝ (H→L[ℝ]H) (v k)) B n) (F 0,G 0) := by
  induction n with
  | zero => simp [algebraEndpointTransfer,operatorMatrix_apply,Matrix.one_apply]
  | succ n ih =>
    have hsub : Icc (n:ℝ) (n+1)⊆Ici (0:ℝ) :=
      fun s hs => (Nat.cast_nonneg n).trans hs.1
    have hh := pair_eq_operator_transfer_on_cell (v n) B F G n (n+1)
      (hFc.mono hsub) (hGc.mono hsub) (hF n) (hG n) (n+1)
      ⟨by linarith,le_rfl⟩
    have hm (M N : AlgebraMat (H→L[ℝ]H)) :
        operatorMatrix (M*N)=operatorMatrix M*operatorMatrix N := operatorMatrixHom.map_mul M N
    simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
      algebraEndpointTransfer,hm,ContinuousLinearMap.mul_apply,← ih] using hh

theorem pair_eq_operator_transfer (v : ℕ→ℝ) (B : H→L[ℝ]H)
    (F G : ℝ→H)
    (hFc : ContinuousOn F (Ici (0:ℝ))) (hGc : ContinuousOn G (Ici (0:ℝ)))
    (hF : ∀ n : ℕ, ∀ s∈Ioo (n:ℝ) (n+1), HasDerivAt F (G s) s)
    (hG : ∀ n : ℕ, ∀ s∈Ioo (n:ℝ) (n+1), HasDerivAt G (v n • F s-B (F s)) s)
    (x : ℝ) (hx : 0≤x) :
    (F x,G x)=operatorMatrix (algebraTransfer
      (fun k => algebraMap ℝ (H→L[ℝ]H) (v k)) B x) (F 0,G 0) := by
  let n := Nat.floor x
  have hxn : x∈Icc (n:ℝ) (n+1) := ⟨Nat.floor_le hx,(Nat.lt_floor_add_one x).le⟩
  have hsub : Icc (n:ℝ) (n+1)⊆Ici (0:ℝ) :=
    fun s hs => (Nat.cast_nonneg n).trans hs.1
  have hh := pair_eq_operator_transfer_on_cell (v n) B F G n (n+1)
    (hFc.mono hsub) (hGc.mono hsub) (hF n) (hG n) x hxn
  rw [hh,pair_eq_operator_endpointTransfer v B F G hFc hGc hF hG n]
  exact congrArg (fun T : (H×H)→L[ℝ](H×H) => T (F 0,G 0))
    (operatorMatrixHom.map_mul _ _).symm

end Complete
end ACInstability.Spectral
