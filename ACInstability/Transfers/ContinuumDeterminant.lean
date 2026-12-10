module
public import ACInstability.Transfers.Euclidean
public import ACInstability.Transfers.ContinuumPiecewise
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Mul

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
namespace ACInstability.Transfer

@[expose] def matrixEntryCLM (i j : Fin 2) : Mat2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := by intro A B; rfl
      map_smul' := by intro c A; rfl }

@[simp] theorem matrixEntryCLM_apply (i j : Fin 2) (A : Mat2) : matrixEntryCLM i j A=A i j := rfl

theorem constantTransfer_entry_hasDerivAt (v E t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => ContinuumTransfer.constantTransfer v E s i j)
      ((ContinuumTransfer.generator v E*ContinuumTransfer.constantTransfer v E t) i j) t := by
  exact (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t
    (ContinuumTransfer.constantTransfer_hasDerivAt v E t)

/-- Liouville's determinant identity, proved by differentiating the actual
Wronskian. This covers all real energies and all cell heights. -/
theorem constantTransfer_det_all (v E t : ℝ) :
    (ContinuumTransfer.constantTransfer v E t).det=1 := by
  let F := ContinuumTransfer.constantTransfer v E
  have hd (s : ℝ) : HasDerivAt (fun t => (F t).det) 0 s := by
    have h := ((constantTransfer_entry_hasDerivAt v E s 0 0).mul
      (constantTransfer_entry_hasDerivAt v E s 1 1)).sub
        ((constantTransfer_entry_hasDerivAt v E s 0 1).mul
          (constantTransfer_entry_hasDerivAt v E s 1 0))
    have hzero : (ContinuumTransfer.generator v E*F s) 0 0*F s 1 1+
        F s 0 0*(ContinuumTransfer.generator v E*F s) 1 1-
        ((ContinuumTransfer.generator v E*F s) 0 1*F s 1 0+
          F s 0 1*(ContinuumTransfer.generator v E*F s) 1 0)=0 := by
      simp [ContinuumTransfer.generator,Matrix.mul_apply,Fin.sum_univ_two]
      ring
    have h' := h.congr_deriv hzero
    apply h'.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun t => by
      simp only [Matrix.det_fin_two,Pi.mul_apply,Pi.sub_apply,F])
  have hh := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa only [F,ContinuumTransfer.constantTransfer_zero,Matrix.det_one] using hh

theorem endpointTransfer_det (v : ℕ → ℝ) (E : ℝ) (n : ℕ) :
    (ContinuumTransfer.endpointTransfer v E n).det=1 := by
  induction n with
  | zero => simp [ContinuumTransfer.endpointTransfer]
  | succ n ih =>
    rw [ContinuumTransfer.endpointTransfer_succ,Matrix.det_mul,constantTransfer_det_all,ih,one_mul]

theorem continuumTransfer_det (v : ℕ → ℝ) (E x : ℝ) :
    (ContinuumTransfer.transfer v E x).det=1 := by
  rw [ContinuumTransfer.transfer,Matrix.det_mul,constantTransfer_det_all,endpointTransfer_det,one_mul]

theorem continuumTransfer_inverse_norm (v : ℕ → ℝ) (E x : ℝ) :
    ‖(ContinuumTransfer.transfer v E x)⁻¹‖=‖ContinuumTransfer.transfer v E x‖ :=
  norm_inverse_of_det_one _ (continuumTransfer_det v E x)
end ACInstability.Transfer
