module
public import ACInstability.Spectral.ContinuumDuhamel

/-! Energy continuity and exact real/complex compatibility of the genuine
continuum fundamental matrices. The embedding reuses the already checked
constant-cell and endpoint identities from ContinuumDuhamel. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.Operator
namespace ACInstability.Spectral

theorem constantTransfer_energy_continuous_scalar
    {𝕜 : Type*} [RCLike 𝕜] (v : 𝕜) (t : ℝ) :
    Continuous (fun E : 𝕜 => ContinuumTransfer.constantTransfer v E t) := by
  unfold ContinuumTransfer.constantTransfer ContinuumTransfer.generator
  apply NormedSpace.exp_continuous.comp
  fun_prop

theorem constantTransfer_energy_continuous (v t : ℝ) :
    Continuous (fun E : ℝ => ContinuumTransfer.constantTransfer (v : ℂ) (E : ℂ) t) :=
  (constantTransfer_energy_continuous_scalar (v : ℂ) t).comp Complex.continuous_ofReal

theorem endpointTransfer_energy_continuous_scalar
    {𝕜 : Type*} [RCLike 𝕜] (v : ℕ → 𝕜) (n : ℕ) :
    Continuous (fun E : 𝕜 => ContinuumTransfer.endpointTransfer v E n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [ContinuumTransfer.endpointTransfer_succ]
    exact (constantTransfer_energy_continuous_scalar (v n) 1).mul ih

theorem continuumTransfer_energy_continuous_scalar
    {𝕜 : Type*} [RCLike 𝕜] (v : ℕ → 𝕜) (x : ℝ) :
    Continuous (fun E : 𝕜 => ContinuumTransfer.transfer v E x) := by
  unfold ContinuumTransfer.transfer
  exact (constantTransfer_energy_continuous_scalar (v (Nat.floor x)) (x-(Nat.floor x : ℝ))).mul
    (endpointTransfer_energy_continuous_scalar v (Nat.floor x))

theorem continuumTransfer_energy_continuous (v : ℕ → ℝ) (x : ℝ) :
    Continuous (fun E : ℝ => ContinuumTransfer.transfer (fun k => (v k : ℂ)) (E : ℂ) x) :=
  (continuumTransfer_energy_continuous_scalar (fun k => (v k : ℂ)) x).comp Complex.continuous_ofReal

theorem continuumTransfer_entry_continuous (v : ℕ → ℝ) (x : ℝ) (i j : Fin 2) :
    Continuous (fun E : ℝ => ContinuumTransfer.transfer (fun k => (v k : ℂ)) (E : ℂ) x i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp (continuumTransfer_energy_continuous v x))

theorem embedRealMatrix_transfer (v : ℕ → ℝ) (E x : ℝ) :
    embedRealMatrix (ContinuumTransfer.transfer v E x)=
      ContinuumTransfer.transfer (fun k => (v k : ℂ)) (E : ℂ) x := by
  unfold ContinuumTransfer.transfer
  rw [embedRealMatrix_mul,embedRealMatrix_constantTransfer]
  congr 1
  exact (continuumComplexEndpoint_real v E (Nat.floor x)).symm

theorem continuumTransfer_entry_norm_sq (v : ℕ → ℝ) (E x : ℝ) (i j : Fin 2) :
    ‖ContinuumTransfer.transfer (fun k => (v k : ℂ)) (E : ℂ) x i j‖^2=
      (ContinuumTransfer.transfer v E x i j)^2 := by
  rw [← embedRealMatrix_transfer]
  change ‖((ContinuumTransfer.transfer v E x i j : ℝ) : ℂ)‖^2=_
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

end ACInstability.Spectral
