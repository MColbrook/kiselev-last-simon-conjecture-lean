module

public import ACInstability.Spectral.ContinuumDuhamel

/-! The interaction-product argument of `Spectral.Duhamel`, instantiated
with the actual continuum exponential cells. The compact analytic cell
error supplies every perturbation constant used below. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped Matrix Matrix.Norms.Operator
open ACInstability.Transfer ACInstability.ContinuumTransfer

namespace ACInstability.Spectral

theorem continuumComplexEndpoint_real_inverse (v : ℕ→ℝ) (E : ℝ) (n : ℕ) :
    (continuumComplexEndpoint v (E:ℂ) n)⁻¹=embedRealMatrix ((endpointTransfer v E n)⁻¹) := by
  rw [continuumComplexEndpoint_real]
  apply Matrix.inv_eq_left_inv
  rw [←embedRealMatrix_mul,Matrix.nonsing_inv_mul _ (by rw [endpointTransfer_det];exact isUnit_one),
    embedRealMatrix_one]

theorem continuumComplexEndpoint_reference_norm_le (v : ℕ→ℝ) (E C : ℝ)
    (hbound : ∀ n : ℕ, euclideanOpNorm (endpointTransfer v E n)≤C) (n : ℕ) :
    ‖continuumComplexEndpoint v (E:ℂ) n‖≤2*C := by
  rw [continuumComplexEndpoint_real]
  exact (embedRealMatrix_norm_le _).trans (mul_le_mul_of_nonneg_left (hbound n) (by norm_num))

theorem continuumComplexEndpoint_reference_inverse_norm_le (v : ℕ→ℝ) (E C : ℝ)
    (hbound : ∀ n : ℕ, euclideanOpNorm (endpointTransfer v E n)≤C) (n : ℕ) :
    ‖(continuumComplexEndpoint v (E:ℂ) n)⁻¹‖≤2*C := by
  rw [continuumComplexEndpoint_real_inverse]
  apply (embedRealMatrix_norm_le _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hi : euclideanOpNorm ((endpointTransfer v E n)⁻¹)=euclideanOpNorm (endpointTransfer v E n) :=
    norm_inverse_of_det_one _ (endpointTransfer_det v E n)
  rw [hi]
  exact hbound n

theorem continuumComplexEndpoint_inverse_mul (v : ℕ→ℝ) (z : ℂ) (n : ℕ) :
    (continuumComplexEndpoint v z n)⁻¹*continuumComplexEndpoint v z n=1 :=
  Matrix.nonsing_inv_mul _ (by rw [continuumComplexEndpoint_det];exact isUnit_one)

theorem continuumComplexEndpoint_mul_inverse (v : ℕ→ℝ) (z : ℂ) (n : ℕ) :
    continuumComplexEndpoint v z n*(continuumComplexEndpoint v z n)⁻¹=1 :=
  Matrix.mul_nonsing_inv _ (by rw [continuumComplexEndpoint_det];exact isUnit_one)

theorem continuum_reference_inverse_step (v : ℕ→ℝ) (E : ℝ) (n : ℕ) :
    (continuumComplexEndpoint v (E:ℂ) (n+1))⁻¹*continuumComplexCell (v n) (E:ℂ)=
      (continuumComplexEndpoint v (E:ℂ) n)⁻¹ := by
  calc
    _ = ((continuumComplexEndpoint v (E:ℂ) (n+1))⁻¹*continuumComplexCell (v n) (E:ℂ))*
        (continuumComplexEndpoint v (E:ℂ) n*(continuumComplexEndpoint v (E:ℂ) n)⁻¹) := by
      rw [continuumComplexEndpoint_mul_inverse,mul_one]
    _ = ((continuumComplexEndpoint v (E:ℂ) (n+1))⁻¹*
        (continuumComplexCell (v n) (E:ℂ)*continuumComplexEndpoint v (E:ℂ) n))*
          (continuumComplexEndpoint v (E:ℂ) n)⁻¹ := by simp only [mul_assoc]
    _ = _ := by
      change ((continuumComplexEndpoint v (E:ℂ) (n+1))⁻¹*
        continuumComplexEndpoint v (E:ℂ) (n+1))*_= _
      rw [continuumComplexEndpoint_inverse_mul,one_mul]

def continuumTransferInteraction (v : ℕ→ℝ) (E : ℝ) (z : ℂ) (n : ℕ) : ComplexMat2 :=
  (continuumComplexEndpoint v (E:ℂ) n)⁻¹*continuumComplexEndpoint v z n

def continuumTransferIncrement (v : ℕ→ℝ) (E : ℝ) (z : ℂ) (n : ℕ) : ComplexMat2 :=
  1+(continuumComplexEndpoint v (E:ℂ) (n+1))⁻¹*
    (continuumComplexCell (v n) z-continuumComplexCell (v n) (E:ℂ))*continuumComplexEndpoint v (E:ℂ) n

theorem continuumTransferInteraction_succ (v : ℕ→ℝ) (E : ℝ) (z : ℂ) (n : ℕ) :
    continuumTransferInteraction v E z (n+1)=
      continuumTransferIncrement v E z n*continuumTransferInteraction v E z n := by
  unfold continuumTransferInteraction continuumTransferIncrement
  symm
  calc
    _ = (continuumComplexEndpoint v (E:ℂ) n)⁻¹*continuumComplexEndpoint v z n+
        (continuumComplexEndpoint v (E:ℂ) (n+1))⁻¹*
          (continuumComplexCell (v n) z-continuumComplexCell (v n) (E:ℂ))*
          (continuumComplexEndpoint v (E:ℂ) n*(continuumComplexEndpoint v (E:ℂ) n)⁻¹)*
          continuumComplexEndpoint v z n := by noncomm_ring
    _ = (continuumComplexEndpoint v (E:ℂ) n)⁻¹*continuumComplexEndpoint v z n+
        (continuumComplexEndpoint v (E:ℂ) (n+1))⁻¹*
          (continuumComplexCell (v n) z-continuumComplexCell (v n) (E:ℂ))*
          continuumComplexEndpoint v z n := by rw [continuumComplexEndpoint_mul_inverse,mul_one]
    _ = ((continuumComplexEndpoint v (E:ℂ) (n+1))⁻¹*continuumComplexCell (v n) (E:ℂ)+
        (continuumComplexEndpoint v (E:ℂ) (n+1))⁻¹*
          (continuumComplexCell (v n) z-continuumComplexCell (v n) (E:ℂ)))*
          continuumComplexEndpoint v z n := by
      rw [continuum_reference_inverse_step]
      noncomm_ring
    _ = (continuumComplexEndpoint v (E:ℂ) (n+1))⁻¹*
        (continuumComplexCell (v n) z*continuumComplexEndpoint v z n) := by noncomm_ring
    _ = _ := rfl

theorem continuumTransferIncrement_norm_le (v : ℕ→ℝ) (E C K ε : ℝ) (hC : 0≤C) (hK : 0≤K)
    (hbound : ∀ n : ℕ, euclideanOpNorm (endpointTransfer v E n)≤C)
    (hcell : ∀ n : ℕ, ‖continuumComplexCell (v n) ((E:ℂ)+(ε:ℂ)*Complex.I)-
      continuumComplexCell (v n) (E:ℂ)‖≤K*|ε|) (n : ℕ) :
    ‖continuumTransferIncrement v E ((E:ℂ)+(ε:ℂ)*Complex.I) n‖≤1+4*C^2*K*|ε| := by
  unfold continuumTransferIncrement
  calc
    _ ≤ 1+‖(continuumComplexEndpoint v (E:ℂ) (n+1))⁻¹*
        (continuumComplexCell (v n) ((E:ℂ)+(ε:ℂ)*Complex.I)-continuumComplexCell (v n) (E:ℂ))*
          continuumComplexEndpoint v (E:ℂ) n‖ := by
      simpa only [norm_one] using norm_add_le (1:ComplexMat2) _
    _ ≤ 1+(‖(continuumComplexEndpoint v (E:ℂ) (n+1))⁻¹‖*
        ‖continuumComplexCell (v n) ((E:ℂ)+(ε:ℂ)*Complex.I)-continuumComplexCell (v n) (E:ℂ)‖)*
          ‖continuumComplexEndpoint v (E:ℂ) n‖ := by
      apply add_le_add le_rfl
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1+((2*C)*(K*|ε|))*(2*C) := by
      apply add_le_add le_rfl
      apply mul_le_mul
      · exact mul_le_mul (continuumComplexEndpoint_reference_inverse_norm_le v E C hbound (n+1))
          (hcell n) (norm_nonneg _) (by positivity)
      · exact continuumComplexEndpoint_reference_norm_le v E C hbound n
      · exact norm_nonneg _
      · positivity
    _ = _ := by ring

theorem continuumTransferInteraction_norm_le_pow (v : ℕ→ℝ) (E C K ε : ℝ) (hC : 0≤C) (hK : 0≤K)
    (hbound : ∀ n : ℕ, euclideanOpNorm (endpointTransfer v E n)≤C)
    (hcell : ∀ n : ℕ, ‖continuumComplexCell (v n) ((E:ℂ)+(ε:ℂ)*Complex.I)-
      continuumComplexCell (v n) (E:ℂ)‖≤K*|ε|) (n : ℕ) :
    ‖continuumTransferInteraction v E ((E:ℂ)+(ε:ℂ)*Complex.I) n‖≤(1+4*C^2*K*|ε|)^n := by
  induction n with
  | zero => simp [continuumTransferInteraction,continuumComplexEndpoint,endpointTransfer]
  | succ n ih =>
    rw [continuumTransferInteraction_succ,pow_succ']
    exact (norm_mul_le _ _).trans
      (mul_le_mul (continuumTransferIncrement_norm_le v E C K ε hC hK hbound hcell n)
        ih (norm_nonneg _) (by positivity))

theorem continuumComplexEndpoint_norm_le_exp (v : ℕ→ℝ) (E C K ε : ℝ) (hC : 0≤C) (hK : 0≤K)
    (hbound : ∀ n : ℕ, euclideanOpNorm (endpointTransfer v E n)≤C)
    (hcell : ∀ n : ℕ, ‖continuumComplexCell (v n) ((E:ℂ)+(ε:ℂ)*Complex.I)-
      continuumComplexCell (v n) (E:ℂ)‖≤K*|ε|) (n : ℕ) :
    ‖continuumComplexEndpoint v ((E:ℂ)+(ε:ℂ)*Complex.I) n‖≤2*C*Real.exp (4*C^2*K*|ε| *(n:ℝ)) := by
  have hpow : (1+4*C^2*K*|ε|)^n≤Real.exp (4*C^2*K*|ε| *(n:ℝ)) := by
    calc
      _ ≤ (Real.exp (4*C^2*K*|ε|))^n := by
        apply pow_le_pow_left₀ (by positivity)
        simpa only [add_comm] using Real.add_one_le_exp (4*C^2*K*|ε|)
      _ = _ := by rw [←Real.exp_nat_mul];congr 1;ring
  have heq : continuumComplexEndpoint v ((E:ℂ)+(ε:ℂ)*Complex.I) n=
      continuumComplexEndpoint v (E:ℂ) n*continuumTransferInteraction v E ((E:ℂ)+(ε:ℂ)*Complex.I) n := by
    rw [continuumTransferInteraction,←mul_assoc,continuumComplexEndpoint_mul_inverse,one_mul]
  rw [heq]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (continuumComplexEndpoint_reference_norm_le v E C hbound n)
      ((continuumTransferInteraction_norm_le_pow v E C K ε hC hK hbound hcell n).trans hpow)
      (norm_nonneg _) (by positivity))

/-- Genuine continuum complex transfers and their inverses remain uniformly
bounded up to the resolvent scale n*|epsilon|≤1. -/
theorem continuum_complex_inverse_uniform_bound (v : ℕ→ℝ) (E C M : ℝ) (hC : 0<C)
    (hbound : ∀ n : ℕ, euclideanOpNorm (endpointTransfer v E n)≤C)
    (hv : ∀ n : ℕ, |v n|≤M) :
    ∃ D : ℝ, 0<D ∧ ∀ ε : ℝ, |ε|≤1 → ∀ n : ℕ, |ε| *(n:ℝ)≤1 →
      ‖(continuumComplexEndpoint v ((E:ℂ)+(ε:ℂ)*Complex.I) n)⁻¹‖≤D := by
  obtain ⟨K,hK,hcell⟩ := continuumComplexCell_uniform_error E M
  refine ⟨4*C*Real.exp (4*C^2*K),by positivity,?_⟩
  intro ε hε n hscale
  have he : ε∈Set.Icc (-1:ℝ) 1 := abs_le.mp hε
  have hc : ∀ i : ℕ, ‖continuumComplexCell (v i) ((E:ℂ)+(ε:ℂ)*Complex.I)-
      continuumComplexCell (v i) (E:ℂ)‖≤K*|ε| := fun i => hcell _ (abs_le.mp (hv i)) _ he
  have hexp : 4*C^2*K*|ε| *(n:ℝ)≤4*C^2*K := by
    nlinarith [mul_le_mul_of_nonneg_left hscale (by positivity : 0≤4*C^2*K)]
  calc
    _ ≤ 2*‖continuumComplexEndpoint v ((E:ℂ)+(ε:ℂ)*Complex.I) n‖ :=
      complex_inverse_norm_le _ (continuumComplexEndpoint_det _ _ _)
    _ ≤ 2*(2*C*Real.exp (4*C^2*K*|ε| *(n:ℝ))) :=
      mul_le_mul_of_nonneg_left (continuumComplexEndpoint_norm_le_exp v E C K ε hC.le hK.le hbound hc n)
        (by norm_num)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (Real.exp_monotone hexp) (by positivity : 0≤4*C)
      nlinarith

end ACInstability.Spectral
