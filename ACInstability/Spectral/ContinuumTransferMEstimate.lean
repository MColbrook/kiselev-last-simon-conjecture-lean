module

public import ACInstability.Spectral.ContinuumTransferStability
public import ACInstability.Spectral.ContinuumWeylTransfer
public import ACInstability.Spectral.TransferMEstimate

/-! The actual continuum Weyl function has a positive uniform imaginary
part at every real energy with uniformly bounded genuine real transfers.
The proof uses checked complex stability, the actual Weyl ODE, the explicit
unit-cell observation bound, and Ward's identity. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped Matrix Matrix.Norms.Operator BigOperators
open Set
open ACInstability.Transfer ACInstability.ContinuumTransfer ACInstability.Continuum

namespace ACInstability.Spectral

theorem continuum_weyl_pair_mass_lower (T : ComplexMat2) (m a b : ℂ) (D : ℝ)
    (hdet : T.det=1) (hstate : T *ᵥ ![1,m]=![a,b]) (_hD : 0≤D) (hinv : ‖T⁻¹‖≤D) :
    1+‖m‖^2≤2*D^2*(‖a‖^2+‖b‖^2) := by
  have hrecover : T⁻¹ *ᵥ ![a,b]=![1,m] := by
    rw [←hstate,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (by rw [hdet];exact isUnit_one),Matrix.one_mulVec]
  have hnorm : ‖(![1,m]:Fin 2→ℂ)‖≤D*‖(![a,b]:Fin 2→ℂ)‖ := by
    rw [←hrecover]
    exact (Matrix.linfty_opNorm_mulVec T⁻¹ ![a,b]).trans
      (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
  have hsq : ‖(![1,m]:Fin 2→ℂ)‖^2≤D^2*‖(![a,b]:Fin 2→ℂ)‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg (![1,m]:Fin 2→ℂ)) hnorm 2
    nlinarith
  have hfirst : 1+‖m‖^2≤2*‖(![1,m]:Fin 2→ℂ)‖^2 := by
    rw [vector_fin_two_norm]
    simp only [norm_one]
    have h1 := le_max_left (1:ℝ) ‖m‖
    have h2 := le_max_right (1:ℝ) ‖m‖
    nlinarith [norm_nonneg m]
  calc
    _ ≤ 2*‖(![1,m]:Fin 2→ℂ)‖^2 := hfirst
    _ ≤ 2*(D^2*‖(![a,b]:Fin 2→ℂ)‖^2) := by linarith
    _ ≤ 2*(D^2*(‖a‖^2+‖b‖^2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (vector_fin_two_norm_sq_le a b) (sq_nonneg D)) (by norm_num)
    _ = _ := by ring

theorem continuum_weyl_prefix_mass_estimate (V : BoundedRealPotential) (v : ℕ→ℝ)
    (hV : ∀ x : ℝ, 0<x → V x=v (Nat.floor x))
    (z : ℂ) (hz : z.im≠0) (M D : ℝ) (hv : ∀ n : ℕ, |v n|≤M) (hD : 0≤D)
    (N : ℕ) (hinv : ∀ n : ℕ, n<N → ‖(continuumComplexEndpoint v z n)⁻¹‖≤D) :
    (N:ℝ)*(1+‖weylM V z‖^2)≤2*D^2*(512*(1+M+‖z‖)^2)*‖weylSolution V z‖^2 := by
  calc
    _ = ∑ n∈Finset.range N, (1+‖weylM V z‖^2) := by simp;ring
    _ ≤ ∑ n∈Finset.range N, 2*D^2*(‖continuumWeylValue V z hz n‖^2+
        ‖continuumWeylDerivative V z hz n‖^2) := by
      apply Finset.sum_le_sum
      intro n hn
      exact continuum_weyl_pair_mass_lower (continuumComplexEndpoint v z n) _ _ _ D
        (continuumComplexEndpoint_det v z n) (continuumWeyl_transfer_state V v hV z hz n)
        hD (hinv n (Finset.mem_range.mp hn))
    _ = 2*D^2*(∑ n∈Finset.range N, (‖continuumWeylValue V z hz n‖^2+
        ‖continuumWeylDerivative V z hz n‖^2)) := by rw [Finset.mul_sum]
    _ ≤ 2*D^2*((512*(1+M+‖z‖)^2)*‖weylSolution V z‖^2) :=
      mul_le_mul_of_nonneg_left (continuumWeyl_prefix_state_bound V v hV z hz M hv N) (by positivity)
    _ = _ := by ring

theorem bounded_continuum_transfer_weyl_im_lower_strong
    (V : BoundedRealPotential) (v : ℕ→ℝ)
    (hV : ∀ x : ℝ, 0<x → V x=v (Nat.floor x))
    (E C M : ℝ) (hC : 0<C)
    (hbound : ∀ n : ℕ, euclideanOpNorm (endpointTransfer v E n)≤C)
    (hv : ∀ n : ℕ, |v n|≤M) :
    ∃ c : ℝ, 0<c ∧ ∀ ε : ℝ, 0<ε → ε≤1/2 →
      c*(1+‖weylM V (⟨E,ε⟩:ℂ)‖^2)≤(weylM V (⟨E,ε⟩:ℂ)).im := by
  obtain ⟨D,hD,hDbound⟩ := continuum_complex_inverse_uniform_bound v E C M hC hbound hv
  have hM : 0≤M := (abs_nonneg (v 0)).trans (hv 0)
  let K : ℝ := 512*(2+M+|E|)^2
  have hK : 0<K := by dsimp [K];positivity
  have hden : 0<4*D^2*K := by positivity
  refine ⟨(4*D^2*K)⁻¹,inv_pos.mpr hden,?_⟩
  intro ε hε hεsmall
  let z : ℂ := ⟨E,ε⟩
  have hz : z.im≠0 := hε.ne'
  have hvertical : z=(E:ℂ)+(ε:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [z]
  have hεabs : |ε|≤1 := by rw [abs_of_pos hε];linarith
  let N := Nat.floor (1/ε)
  have hfloor : (N:ℝ)≤1/ε := Nat.floor_le (by positivity)
  have hscale : ε*(N:ℝ)≤1 := by
    have h := (le_div_iff₀ hε).mp hfloor
    nlinarith
  have hfloor' : 1/ε<(N:ℝ)+1 := Nat.lt_floor_add_one (1/ε)
  have hlower : (1/2:ℝ)≤ε*(N:ℝ) := by
    have h := (div_lt_iff₀ hε).mp hfloor'
    nlinarith
  have hinv (n : ℕ) (hn : n<N) : ‖(continuumComplexEndpoint v z n)⁻¹‖≤D := by
    rw [hvertical]
    apply hDbound ε hεabs n
    rw [abs_of_pos hε]
    have hnat : (n:ℝ)≤N := by exact_mod_cast hn.le
    exact (mul_le_mul_of_nonneg_left hnat hε.le).trans hscale
  have hmass := continuum_weyl_prefix_mass_estimate V v hV z hz M D hv hD.le N hinv
  have hznorm : ‖z‖≤|E|+1 := by
    rw [hvertical]
    calc
      _ ≤ ‖(E:ℂ)‖+‖(ε:ℂ)*Complex.I‖ := norm_add_le _ _
      _ = |E|+|ε| := by simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one]
      _ ≤ _ := by linarith
  have hKbound : 512*(1+M+‖z‖)^2≤K := by
    have h := pow_le_pow_left₀ (by positivity : 0≤1+M+‖z‖) (by linarith : 1+M+‖z‖≤2+M+|E|) 2
    dsimp [K]
    linarith
  have hmass' : (N:ℝ)*(1+‖weylM V z‖^2)≤2*D^2*K*‖weylSolution V z‖^2 :=
    hmass.trans (by
      have h := mul_le_mul_of_nonneg_right hKbound (by positivity : 0≤2*D^2*‖weylSolution V z‖^2)
      nlinarith)
  have hward : ε*‖weylSolution V z‖^2=(weylM V z).im :=
    (weyl_ward V z hz).symm
  have hscaled : ε*(N:ℝ)*(1+‖weylM V z‖^2)≤2*D^2*K*(weylM V z).im := by
    calc
      _ = ε*((N:ℝ)*(1+‖weylM V z‖^2)) := by ring
      _ ≤ ε*(2*D^2*K*‖weylSolution V z‖^2) := mul_le_mul_of_nonneg_left hmass' hε.le
      _ = 2*D^2*K*(ε*‖weylSolution V z‖^2) := by ring
      _ = _ := by rw [hward]
  have hhalf : (1/2:ℝ)*(1+‖weylM V z‖^2)≤2*D^2*K*(weylM V z).im :=
    (mul_le_mul_of_nonneg_right hlower (by positivity)).trans hscaled
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hden).mpr
  nlinarith

theorem bounded_continuum_transfer_weyl_im_lower
    (V : BoundedRealPotential) (v : ℕ→ℝ)
    (hV : ∀ x : ℝ, 0<x → V x=v (Nat.floor x))
    (E C M : ℝ) (hC : 0<C)
    (hbound : ∀ n : ℕ, euclideanOpNorm (endpointTransfer v E n)≤C)
    (hv : ∀ n : ℕ, |v n|≤M) :
    ∃ c : ℝ, 0<c ∧ ∀ ε : ℝ, 0<ε → ε≤1/2 → c≤(weylM V (⟨E,ε⟩:ℂ)).im := by
  obtain ⟨c,hc,h⟩ := bounded_continuum_transfer_weyl_im_lower_strong V v hV E C M hC hbound hv
  refine ⟨c,hc,?_⟩
  intro ε hε hs
  have hprod : 0≤c*‖weylM V (⟨E,ε⟩:ℂ)‖^2 := mul_nonneg hc.le (sq_nonneg _)
  exact (by nlinarith : c≤c*(1+‖weylM V (⟨E,ε⟩:ℂ)‖^2)).trans (h ε hε hs)

end ACInstability.Spectral
