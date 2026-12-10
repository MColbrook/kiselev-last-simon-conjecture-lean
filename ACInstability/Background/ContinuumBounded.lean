module

public import ACInstability.Background.ContinuumNormalized

/-! Almost-every-energy uniform boundedness of the genuine background
Schrödinger fundamental solution at every real spatial position x≥0. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Set Filter MeasureTheory
open ACInstability.Transfer ACInstability.ContinuumTransfer

namespace ACInstability.Background

theorem continuumConjugate_recover (E : ℝ) (hE : 0<E) (A : Mat2) :
    A = continuumBasis (Real.sqrt E) * continuumConjugate E A *
      (continuumBasis (Real.sqrt E))⁻¹ := by
  unfold continuumConjugate
  symm
  calc
    _ = (continuumBasis (Real.sqrt E) * (continuumBasis (Real.sqrt E))⁻¹) * A *
        (continuumBasis (Real.sqrt E) * (continuumBasis (Real.sqrt E))⁻¹) := by
      simp only [mul_assoc]
    _ = A := by rw [Matrix.mul_nonsing_inv _ (continuumBasis_isUnit_det E hE)]; simp

theorem background_continuum_normalized_endpoints_bounded (E : ℝ) (hE : 0<E)
    (hgood : EventuallyGoodWave (Real.sqrt E)) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ,
      ‖continuumConjugate E (endpointTransfer backgroundSite E n)‖ ≤ C := by
  obtain ⟨D, hD, hlate⟩ := eventually_background_continuum_endpoint_bound E hE hgood
  let delta : ℕ → ℝ := fun t => D*Real.sqrt (barrierHeight (t+3))
  have hdelta : ∀ t, 0≤delta t := by intro t; unfold delta; positivity
  have hsum : Summable delta :=
    ((summable_nat_add_iff 3).mpr sqrt_barrierHeight_summable).mul_left D
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hlate
  let K : ℝ := 1+∑ n ∈ Finset.range (blockStart J+1),
    ‖continuumConjugate E (endpointTransfer backgroundSite E n)‖
  have hKpos : 0<K := by unfold K; positivity
  have hKbound (n : ℕ) (hn : n≤blockStart J) :
      ‖continuumConjugate E (endpointTransfer backgroundSite E n)‖ ≤ K := by
    have hsingle : ‖continuumConjugate E (endpointTransfer backgroundSite E n)‖ ≤
        ∑ i ∈ Finset.range (blockStart J+1),
          ‖continuumConjugate E (endpointTransfer backgroundSite E i)‖ :=
      Finset.single_le_sum
        (f := fun i : ℕ => ‖continuumConjugate E (endpointTransfer backgroundSite E i)‖)
        (s := Finset.range (blockStart J+1))
        (fun i _ => norm_nonneg (continuumConjugate E (endpointTransfer backgroundSite E i)))
        (Finset.mem_range.mpr (by omega : n<blockStart J+1))
    dsimp [K]
    linarith
  have hboundary : ∀ t : ℕ, J≤t →
      ‖continuumConjugate E (endpointTransfer backgroundSite E (blockStart t))‖ ≤
        K*Real.exp (∑ r ∈ Finset.range t, delta r) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      exact (hKbound _ le_rfl).trans (by
        have hexp : 1≤Real.exp (∑ r ∈ Finset.range J, delta r) :=
          Real.one_le_exp_iff.mpr (Finset.sum_nonneg fun r _ => hdelta r)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hKpos.le)
    | succ t ht ih =>
      rw [blockStart_succ, endpointTransfer_concat, continuumConjugate_mul E hE]
      calc
        _ ≤ ‖continuumConjugate E (continuumEndpointFrom backgroundSite E (blockStart t) (blockLength t))‖ *
            ‖continuumConjugate E (endpointTransfer backgroundSite E (blockStart t))‖ := norm_mul_le _ _
        _ ≤ (1+delta t)*(K*Real.exp (∑ r ∈ Finset.range t, delta r)) :=
          mul_le_mul (hJ t ht (blockLength t) le_rfl) ih (norm_nonneg _) (by positivity)
        _ ≤ Real.exp (delta t)*(K*Real.exp (∑ r ∈ Finset.range t, delta r)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa only [add_comm] using Real.add_one_le_exp (delta t)
        _ = _ := by rw [Finset.sum_range_succ, Real.exp_add]; ring
  have htotal : 0≤∑' t : ℕ, delta t := tsum_nonneg hdelta
  have hbudget (t : ℕ) : (∑ r ∈ Finset.range t, delta r) ≤ ∑' r : ℕ, delta r :=
    Summable.sum_le_tsum _ (fun r _ => hdelta r) hsum
  refine ⟨K*Real.exp (∑' t : ℕ, delta t), mul_pos hKpos (Real.exp_pos _), ?_⟩
  intro n
  by_cases hlate : J≤blockIndex n
  · have hconcat := endpointTransfer_concat backgroundSite E (blockStart (blockIndex n)) (blockOffset n)
    rw [← site_eq_start_add_offset n] at hconcat
    rw [hconcat, continuumConjugate_mul E hE]
    calc
      _ ≤ ‖continuumConjugate E (continuumEndpointFrom backgroundSite E (blockStart (blockIndex n)) (blockOffset n))‖ *
          ‖continuumConjugate E (endpointTransfer backgroundSite E (blockStart (blockIndex n)))‖ := norm_mul_le _ _
      _ ≤ (1+delta (blockIndex n))*(K*Real.exp (∑ r ∈ Finset.range (blockIndex n), delta r)) :=
        mul_le_mul (hJ _ hlate _ (blockOffset_lt n).le) (hboundary _ hlate)
          (norm_nonneg _) (by positivity)
      _ ≤ Real.exp (delta (blockIndex n))*(K*Real.exp (∑ r ∈ Finset.range (blockIndex n), delta r)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [add_comm] using Real.add_one_le_exp (delta (blockIndex n))
      _ = K*Real.exp (∑ r ∈ Finset.range (blockIndex n+1), delta r) := by
        rw [Finset.sum_range_succ, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_monotone (hbudget _)) hKpos.le
  · have hlt : blockIndex n+1≤J := by omega
    have hstart := blockStart_strictMono.monotone hlt
    have hnend := site_lt_block_end n
    have hnear : n≤blockStart J := by omega
    exact (hKbound n hnear).trans (by
      have hexp : 1≤Real.exp (∑' r : ℕ, delta r) := Real.one_le_exp_iff.mpr htotal
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hKpos.le)

theorem background_continuum_endpoints_bounded (E : ℝ) (hE : 0<E)
    (hgood : EventuallyGoodWave (Real.sqrt E)) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, ‖endpointTransfer backgroundSite E n‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := background_continuum_normalized_endpoints_bounded E hE hgood
  refine ⟨1+‖continuumBasis (Real.sqrt E)‖*C*‖(continuumBasis (Real.sqrt E))⁻¹‖,
    by positivity, ?_⟩
  intro n
  calc
    _ = ‖continuumBasis (Real.sqrt E)*continuumConjugate E (endpointTransfer backgroundSite E n)*
        (continuumBasis (Real.sqrt E))⁻¹‖ := congrArg norm (continuumConjugate_recover E hE _)
    _ ≤ (‖continuumBasis (Real.sqrt E)‖*‖continuumConjugate E (endpointTransfer backgroundSite E n)‖)*
        ‖(continuumBasis (Real.sqrt E))⁻¹‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (‖continuumBasis (Real.sqrt E)‖*C)*‖(continuumBasis (Real.sqrt E))⁻¹‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ _ := by linarith

/-- Literal continuum ODE transfer, uniformly in every real spatial point. -/
theorem background_continuum_transfer_bounded (E : ℝ) (hE : 0<E)
    (hgood : EventuallyGoodWave (Real.sqrt E)) :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 0≤x → ‖ContinuumTransfer.transfer backgroundSite E x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := background_continuum_endpoints_bounded E hE hgood
  obtain ⟨M, hM, hpartial⟩ := constantTransfer_uniform_partial_bound E (1/8)
  refine ⟨M*C, mul_pos hM hC, ?_⟩
  intro x hx
  have hfloor : (Nat.floor x:ℝ)≤x := Nat.floor_le hx
  have hupper : x<(Nat.floor x:ℝ)+1 := Nat.lt_floor_add_one x
  rw [transfer_on_closed_cell backgroundSite E (Nat.floor x) x ⟨hfloor,hupper.le⟩]
  exact (norm_mul_le _ _).trans (mul_le_mul
    (hpartial _ ⟨backgroundSite_nonneg _,backgroundSite_le_eighth _⟩ _ ⟨by linarith, by linarith⟩)
    (hbound _) (norm_nonneg _) hM.le)

theorem ae_background_continuum_transfer_bounded :
    ∀ᵐ E : ℝ ∂volume, 0<E → ∃ C : ℝ, 0<C ∧
      ∀ x : ℝ, 0≤x → ‖ContinuumTransfer.transfer backgroundSite E x‖ ≤ C := by
  filter_upwards [ae_eventually_continuum_energy_good] with E hE hpos
  exact background_continuum_transfer_bounded E hpos (hE hpos.le)

end ACInstability.Background
