module

public import ACInstability.Spectral.Duhamel
public import ACInstability.Spectral.Resolvent
public import Mathlib.Tactic.LinearCombination

/-! The genuine resolvent vector, its Weyl recurrence, and Ward identity.
These connect the transfer estimates to the actual scalar spectral measure. -/

public section
noncomputable section

open scoped InnerProductSpace ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
open MeasureTheory Set Filter
open ACInstability.Transfer

namespace ACInstability.Spectral

theorem operatorResolvent_solves {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : 0 < z.im) (f : H) :
    A (operatorResolvent A z f) - z • operatorResolvent A z f = f := by
  have h := congrArg (fun T : H →L[ℂ] H => T f) (operatorResolvent_right_inverse A hA z hz)
  exact h

/-- Ward's identity with the actual `R=(A-zI)⁻¹` sign convention. -/
theorem operatorResolvent_ward {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : 0 < z.im) (f : H) :
    z.im * ‖operatorResolvent A z f‖ ^ 2 = (inner ℂ f (operatorResolvent A z f)).im := by
  let u := operatorResolvent A z f
  have heq : A u - z • u = f := operatorResolvent_solves A hA z hz f
  have hreal : (inner ℂ u (A u)).im = 0 := hA.isSymmetric.im_inner_self_apply u
  have hsymm : inner ℂ (A u) u = inner ℂ u (A u) := hA.isSymmetric u u
  change z.im * ‖u‖ ^ 2 = (inner ℂ f u).im
  rw [← heq, inner_sub_left, inner_smul_left, hsymm,
    inner_self_eq_norm_sq_to_K]
  simp [Complex.sub_im, Complex.mul_im, hreal, pow_two]

/-- The actual first-site resolvent column of the bounded half-line Jacobi operator. -/
@[expose] def resolventColumn (v : ℕ →ᵇ ℝ) (z : ℂ) : Discrete.State :=
  operatorResolvent (Discrete.jacobi v) z (Discrete.delta 0)

/-- The actual first-site Weyl m-function, with positive imaginary part. -/
@[expose] def firstSiteM (v : ℕ →ᵇ ℝ) (z : ℂ) : ℂ :=
  inner ℂ (Discrete.delta 0) (resolventColumn v z)

theorem firstSiteM_eq_coordinate (v : ℕ →ᵇ ℝ) (z : ℂ) :
    firstSiteM v z = resolventColumn v z 0 := by
  simp [firstSiteM, Discrete.delta, lp.inner_single_left]

theorem resolventColumn_ward (v : ℕ →ᵇ ℝ) (z : ℂ) (hz : 0 < z.im) :
    z.im * ‖resolventColumn v z‖ ^ 2 = (firstSiteM v z).im :=
  operatorResolvent_ward (Discrete.jacobi v) (Discrete.jacobi_selfAdjoint v) z hz (Discrete.delta 0)

theorem resolventColumn_equation (v : ℕ →ᵇ ℝ) (z : ℂ) (hz : 0 < z.im) :
    Discrete.jacobi v (resolventColumn v z) - z • resolventColumn v z = Discrete.delta 0 :=
  operatorResolvent_solves (Discrete.jacobi v) (Discrete.jacobi_selfAdjoint v) z hz (Discrete.delta 0)

theorem resolventColumn_first_recurrence (v : ℕ →ᵇ ℝ) (z : ℂ) (hz : 0 < z.im) :
    resolventColumn v z 1 = (z - (v 0 : ℂ)) * resolventColumn v z 0 + 1 := by
  have h := congrArg (fun u : Discrete.State => u 0) (resolventColumn_equation v z hz)
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    Discrete.jacobi_zero_coordinate, Discrete.delta, lp.single_apply, Pi.single_eq_same] at h
  linear_combination h

theorem resolventColumn_recurrence (v : ℕ →ᵇ ℝ) (z : ℂ) (hz : 0 < z.im) (n : ℕ) :
    resolventColumn v z (n + 2) =
      (z - (v (n + 1) : ℂ)) * resolventColumn v z (n + 1) - resolventColumn v z n := by
  have h := congrArg (fun u : Discrete.State => u (n + 1)) (resolventColumn_equation v z hz)
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    Discrete.jacobi_succ_coordinate, Discrete.delta, lp.single_apply, Pi.single_apply,
    Nat.succ_ne_zero, ite_false] at h
  linear_combination h

/-- The artificial left boundary value is `-1`, exactly accounting for the
unit source in the resolvent equation at the first site. -/
@[expose] def weylState (u : ℕ → ℂ) : ℕ → (Fin 2 → ℂ)
  | 0 => ![u 0, -1]
  | n + 1 => ![u (n + 1), u n]

theorem complexStep_propagates_weylState (v : ℕ → ℝ) (z : ℂ) (u : ℕ → ℂ)
    (hfirst : u 1 = (z - (v 0 : ℂ)) * u 0 + 1)
    (hrec : ∀ n : ℕ, u (n + 2) = (z - (v (n + 1) : ℂ)) * u (n + 1) - u n) (n : ℕ) :
    complexStep z (v n) *ᵥ weylState u n = weylState u (n + 1) := by
  cases n with
  | zero =>
    ext i
    fin_cases i <;> simp [complexStep, weylState, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hfirst]
  | succ n =>
    ext i
    fin_cases i <;>
      simp [complexStep, weylState, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrec n,
        Nat.add_assoc]
    all_goals ring

theorem complexTransfer_propagates_weylState (v : ℕ → ℝ) (z : ℂ) (u : ℕ → ℂ)
    (hfirst : u 1 = (z - (v 0 : ℂ)) * u 0 + 1)
    (hrec : ∀ n : ℕ, u (n + 2) = (z - (v (n + 1) : ℂ)) * u (n + 1) - u n) (n : ℕ) :
    complexTransfer v z n *ᵥ ![u 0, -1] = weylState u n := by
  induction n with
  | zero => simp [complexTransfer, weylState]
  | succ n ih =>
    rw [complexTransfer, ← Matrix.mulVec_mulVec, ih,
      complexStep_propagates_weylState v z u hfirst hrec n]

theorem resolventColumn_transfer_state (v : ℕ →ᵇ ℝ) (z : ℂ) (hz : 0 < z.im) (n : ℕ) :
    complexTransfer v z n *ᵥ ![firstSiteM v z, -1] = weylState (resolventColumn v z) n := by
  rw [firstSiteM_eq_coordinate]
  exact complexTransfer_propagates_weylState v z (resolventColumn v z)
    (resolventColumn_first_recurrence v z hz) (resolventColumn_recurrence v z hz) n

theorem firstSiteM_eq_cauchyTransform (v : ℕ →ᵇ ℝ) (z : ℂ) (hz : 0 < z.im) :
    firstSiteM v z = cauchyTransform (discreteMeasure v) z :=
  vectorMeasure_cauchyTransform (Discrete.jacobi v) (Discrete.jacobi_selfAdjoint v)
    (Discrete.delta 0) z hz

theorem vector_fin_two_norm (a b : ℂ) : ‖(![a, b] : Fin 2 → ℂ)‖ = max ‖a‖ ‖b‖ := by
  simp [Pi.norm_def, Finset.univ_fin2]

theorem vector_fin_two_norm_sq_le (a b : ℂ) :
    ‖(![a, b] : Fin 2 → ℂ)‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [vector_fin_two_norm]
  rcases le_total ‖a‖ ‖b‖ with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg ‖a‖]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg ‖b‖]

theorem weyl_pair_mass_lower (T : ComplexMat2) (m a b : ℂ) (D : ℝ)
    (hdet : T.det = 1) (hstate : T *ᵥ ![m, -1] = ![a, b]) (_hD : 0 ≤ D)
    (hinv : ‖T⁻¹‖ ≤ D) :
    1 + ‖m‖ ^ 2 ≤ 2 * D ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hrecover : T⁻¹ *ᵥ ![a, b] = ![m, -1] := by
    rw [← hstate, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one), Matrix.one_mulVec]
  have hnorm : ‖(![m, -1] : Fin 2 → ℂ)‖ ≤ D * ‖(![a, b] : Fin 2 → ℂ)‖ := by
    rw [← hrecover]
    exact (Matrix.linfty_opNorm_mulVec T⁻¹ ![a, b]).trans
      (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
  have hsq : ‖(![m, -1] : Fin 2 → ℂ)‖ ^ 2 ≤ D ^ 2 * ‖(![a, b] : Fin 2 → ℂ)‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg (![m, -1] : Fin 2 → ℂ)) hnorm 2
    nlinarith
  have hfirst : 1 + ‖m‖ ^ 2 ≤ 2 * ‖(![m, -1] : Fin 2 → ℂ)‖ ^ 2 := by
    rw [vector_fin_two_norm]
    simp only [norm_neg, norm_one]
    have hm := le_max_left ‖m‖ (1 : ℝ)
    have hone := le_max_right ‖m‖ (1 : ℝ)
    nlinarith [norm_nonneg m]
  calc
    _ ≤ 2 * ‖(![m, -1] : Fin 2 → ℂ)‖ ^ 2 := hfirst
    _ ≤ 2 * (D ^ 2 * ‖(![a, b] : Fin 2 → ℂ)‖ ^ 2) := by linarith
    _ ≤ 2 * (D ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (vector_fin_two_norm_sq_le a b) (sq_nonneg D)) (by norm_num)
    _ = _ := by ring

theorem state_square_sum_range_le (u : Discrete.State) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖u n‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  have hs : HasSum (fun n : ℕ => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) u
  calc
    _ ≤ ∑' n : ℕ, ‖u n‖ ^ 2 :=
      Summable.sum_le_tsum _ (fun n _ => sq_nonneg ‖u n‖) hs.summable
    _ = _ := hs.tsum_eq

theorem state_square_sum_succ_le (u : Discrete.State) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖u (n + 1)‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  have h := state_square_sum_range_le u (N + 1)
  rw [Finset.sum_range_succ'] at h
  nlinarith [sq_nonneg ‖u 0‖]

theorem state_pair_square_sum_le (u : Discrete.State) (N : ℕ) :
    (∑ n ∈ Finset.range N, (‖u (n + 1)‖ ^ 2 + ‖u n‖ ^ 2)) ≤ 2 * ‖u‖ ^ 2 := by
  rw [Finset.sum_add_distrib]
  linarith [state_square_sum_range_le u N, state_square_sum_succ_le u N]

/-- Every finite prefix of the genuine Weyl solution has the lower mass
forced by the inverse transfer bound; the upper mass is its actual ℓ² norm. -/
theorem resolvent_prefix_mass_estimate (v : ℕ →ᵇ ℝ) (E C : ℝ) (hC : 0 < C)
    (hbound : ∀ n : ℕ, euclideanOpNorm (discreteTransfer v E n) ≤ C)
    (z : ℂ) (hz : 0 < z.im) (N : ℕ) (hscale : ‖z - (E : ℂ)‖ * (N : ℝ) ≤ 1) :
    (N : ℝ) * (1 + ‖firstSiteM v z‖ ^ 2) ≤
      4 * (4 * C * Real.exp (4 * C ^ 2)) ^ 2 * ‖resolventColumn v z‖ ^ 2 := by
  let D := 4 * C * Real.exp (4 * C ^ 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hpair (n : ℕ) (hn : n < N) : 1 + ‖firstSiteM v z‖ ^ 2 ≤
      2 * D ^ 2 * (‖resolventColumn v z (n + 1)‖ ^ 2 + ‖resolventColumn v z n‖ ^ 2) := by
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr hn
    have hscale' : ‖z - (E : ℂ)‖ * ((n + 1 : ℕ) : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hcast (norm_nonneg _)).trans hscale
    apply weyl_pair_mass_lower (complexTransfer v z (n + 1)) (firstSiteM v z)
      (resolventColumn v z (n + 1)) (resolventColumn v z n) D
      (complexTransfer_det v z (n + 1)) (resolventColumn_transfer_state v z hz (n + 1)) hD
    exact complexTransfer_inverse_uniform_bound v E C hC.le hbound z (n + 1) hscale'
  calc
    _ = ∑ _n ∈ Finset.range N, (1 + ‖firstSiteM v z‖ ^ 2) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.range N,
        2 * D ^ 2 * (‖resolventColumn v z (n + 1)‖ ^ 2 + ‖resolventColumn v z n‖ ^ 2) :=
      Finset.sum_le_sum fun n hn => hpair n (Finset.mem_range.mp hn)
    _ = 2 * D ^ 2 * (∑ n ∈ Finset.range N,
        (‖resolventColumn v z (n + 1)‖ ^ 2 + ‖resolventColumn v z n‖ ^ 2)) := by
      rw [Finset.mul_sum]
    _ ≤ 2 * D ^ 2 * (2 * ‖resolventColumn v z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (state_pair_square_sum_le (resolventColumn v z) N) (by positivity)
    _ = _ := by dsimp [D]; ring

theorem norm_vertical_difference (E ε : ℝ) (hε : 0 ≤ ε) :
    ‖(⟨E, ε⟩ : ℂ) - (E : ℂ)‖ = ε := by
  have heq : (⟨E, ε⟩ : ℂ) - (E : ℂ) = (ε : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε,
    Complex.norm_I, mul_one]

/-- A bound on the actual real Euclidean transfer matrices gives a uniform
lower Weyl bound throughout the upper-half-plane scale. This is proved here
from discrete variation of constants, the actual resolvent equation, and
Ward's identity, without importing an unproved Last--Simon statement. -/
theorem bounded_real_transfer_im_lower_strong (v : ℕ →ᵇ ℝ) (E C : ℝ) (hC : 0 < C)
    (hbound : ∀ n : ℕ, euclideanOpNorm (discreteTransfer v E n) ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      c * (1 + ‖firstSiteM v (⟨E, ε⟩ : ℂ)‖ ^ 2) ≤ (firstSiteM v (⟨E, ε⟩ : ℂ)).im := by
  let D := 4 * C * Real.exp (4 * C ^ 2)
  have hD : 0 < D := by unfold D; positivity
  have hden : 0 < 8 * D ^ 2 := by positivity
  refine ⟨(8 * D ^ 2)⁻¹, inv_pos.mpr hden, ?_⟩
  intro ε hε hεsmall
  let N := ⌊1 / ε⌋₊
  have hfloor : (N : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
  have hscale : ε * (N : ℝ) ≤ 1 := by
    have h := (le_div_iff₀ hε).mp hfloor
    nlinarith
  have hfloor' : 1 / ε < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / ε)
  have hlower : (1 / 2 : ℝ) ≤ ε * (N : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hfloor'
    nlinarith
  have hz : 0 < (⟨E, ε⟩ : ℂ).im := hε
  have hnormScale : ‖(⟨E, ε⟩ : ℂ) - (E : ℂ)‖ * (N : ℝ) ≤ 1 := by
    rw [norm_vertical_difference E ε hε.le]
    exact hscale
  have hmass := resolvent_prefix_mass_estimate v E C hC hbound (⟨E, ε⟩ : ℂ) hz N hnormScale
  have hward : ε * ‖resolventColumn v (⟨E, ε⟩ : ℂ)‖ ^ 2 =
      (firstSiteM v (⟨E, ε⟩ : ℂ)).im := resolventColumn_ward v (⟨E, ε⟩ : ℂ) hz
  have hscaled : ε * (N : ℝ) * (1 + ‖firstSiteM v (⟨E, ε⟩ : ℂ)‖ ^ 2) ≤
      4 * D ^ 2 * (firstSiteM v (⟨E, ε⟩ : ℂ)).im := by
    calc
      _ = ε * ((N : ℝ) * (1 + ‖firstSiteM v (⟨E, ε⟩ : ℂ)‖ ^ 2)) := by ring
      _ ≤ ε * (4 * D ^ 2 * ‖resolventColumn v (⟨E, ε⟩ : ℂ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmass hε.le
      _ = 4 * D ^ 2 * (ε * ‖resolventColumn v (⟨E, ε⟩ : ℂ)‖ ^ 2) := by ring
      _ = _ := by rw [hward]
  have hhalf : (1 / 2 : ℝ) * (1 + ‖firstSiteM v (⟨E, ε⟩ : ℂ)‖ ^ 2) ≤
      4 * D ^ 2 * (firstSiteM v (⟨E, ε⟩ : ℂ)).im :=
    (mul_le_mul_of_nonneg_right hlower (by positivity)).trans hscaled
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hden).mpr
  nlinarith

theorem bounded_real_transfer_im_lower (v : ℕ →ᵇ ℝ) (E C : ℝ) (hC : 0 < C)
    (hbound : ∀ n : ℕ, euclideanOpNorm (discreteTransfer v E n) ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      c ≤ (firstSiteM v (⟨E, ε⟩ : ℂ)).im := by
  obtain ⟨c, hc, h⟩ := bounded_real_transfer_im_lower_strong v E C hC hbound
  refine ⟨c, hc, ?_⟩
  intro ε hε hεsmall
  calc
    c = c * 1 := by ring
    _ ≤ c * (1 + ‖firstSiteM v (⟨E, ε⟩ : ℂ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖firstSiteM v (⟨E, ε⟩ : ℂ)‖]) hc.le
    _ ≤ _ := h ε hε hεsmall

end ACInstability.Spectral
