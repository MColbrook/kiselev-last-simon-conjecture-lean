module

public import ACInstability.Spectral.ContinuumTransferMEstimate
public import ACInstability.Background.Continuum
public import ACInstability.Potentials.ContinuumBounded

/-! The genuine Weyl function of the actual constructed background has
uniformly positive imaginary part at almost every positive real energy. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
open ACInstability.Transfer ACInstability.ContinuumTransfer ACInstability.Continuum

namespace ACInstability.Spectral

theorem ae_background_continuum_weyl_im_lower :
    ∀ᵐ E : ℝ ∂volume, 0<E → ∃ c : ℝ, 0<c ∧
      ∀ ε : ℝ, 0<ε → ε≤1/2 → c≤(weylM boundedContinuumBackground (⟨E,ε⟩:ℂ)).im := by
  filter_upwards [Background.ae_background_continuum_transfer_bounded] with E hE hpos
  obtain ⟨C,hC,hbound⟩ := hE hpos
  have hend : ∀ n : ℕ, euclideanOpNorm (endpointTransfer backgroundSite E n)≤C := by
    intro n
    have h := hbound (n:ℝ) (Nat.cast_nonneg n)
    rw [transfer_nat] at h
    exact h
  have hshape : ∀ x : ℝ, 0<x → boundedContinuumBackground x=backgroundSite (Nat.floor x) :=
    fun _ _ => rfl
  have hv : ∀ n : ℕ, |backgroundSite n|≤(1/8:ℝ) := fun n => by
    rw [abs_of_nonneg (backgroundSite_nonneg n)]
    exact backgroundSite_le_eighth n
  exact bounded_continuum_transfer_weyl_im_lower boundedContinuumBackground backgroundSite hshape
    E C (1/8) hC hend hv

end ACInstability.Spectral
