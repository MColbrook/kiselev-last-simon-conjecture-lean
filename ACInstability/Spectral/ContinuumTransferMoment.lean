module
public import ACInstability.Spectral.ContinuumTransferVectors
public import ACInstability.Spectral.CompactMoments
public import ACInstability.Spectral.ContinuumBoundaryDensity
public import ACInstability.Spectral.TransferMoment

/-! Uniform compact-energy squared-transfer moments for the genuine common
AC Weyl measure. The scalar moment bounds are obtained from the actual
operator's spatial Riesz vectors. The final norm is explicitly the real
Euclidean operator norm, as in the paper. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set
open scoped InnerProductSpace LinearPMap Matrix Matrix.Norms.L2Operator
namespace ACInstability.Spectral
open ACInstability.Continuum

@[expose] def continuumEntryMomentBound (V : BoundedRealPotential) (R : ℝ) : ℝ :=
  (‖boundaryLift‖*(3+2*(R+(V.bound:ℝ))))^2+
    (‖boundaryLift‖*(2+3*(R+(V.bound:ℝ))))^2

@[expose] def continuumMomentBound (V : BoundedRealPotential) (R : ℝ) : ℝ :=
  1+4*continuumEntryMomentBound V R

theorem continuumMomentBound_pos (V : BoundedRealPotential) (R : ℝ) :
    0 < continuumMomentBound V R := by
  unfold continuumMomentBound continuumEntryMomentBound
  positivity

theorem commonWeylMeasure_dirichlet_entry_moment
    (V : BoundedRealPotential) (v : ℕ → ℝ)
    (hV : ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1), V t=v n)
    (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) :
    (∫ E in Icc (-R) R,
      ‖ContinuumTransfer.transfer (fun k => (v k : ℂ)) (E : ℂ) x i 1‖^2 ∂commonWeylMeasure V) ≤
        continuumEntryMomentBound V R := by
  have hm := (weylCayley V).compact_boundary_moment_le (commonWeylMeasure V)
    (weylSolution V Complex.I) (commonWeylMeasure_le V) R hR
    (fun E : ℝ => ContinuumTransfer.transfer (fun k => (v k : ℂ)) (E : ℂ) x i 1)
    (continuumTransfer_entry_continuous v x i 1)
  rw [← (weylCayley V).compactTransfer_apply_boundaryVector v R hR x i 1] at hm
  have hp := dirichlet_band_pair_eq_borel_transfer V v hV R hR x hx
  fin_cases i
  · have he := congrArg (fun p : HalfLineL2×HalfLineL2 => ‖p.1‖^2) hp
    dsimp only at he
    have hn := (weylCayley V).norm_bandEvaluationVector_le
      (boundary := .dirichlet) (V := V) R hR x.toNNReal
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖boundaryLift‖*(3+2*(R+(V.bound:ℝ))))).mpr hn
    exact hm.trans (he.symm.le.trans (hs.trans (le_add_of_nonneg_right (sq_nonneg _))))
  · have he := congrArg (fun p : HalfLineL2×HalfLineL2 => ‖p.2‖^2) hp
    dsimp only at he
    have hn := (weylCayley V).norm_bandDerivativeVector_le
      (boundary := .dirichlet) (V := V) R hR x.toNNReal
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖boundaryLift‖*(2+3*(R+(V.bound:ℝ))))).mpr hn
    exact hm.trans (he.symm.le.trans (hs.trans (le_add_of_nonneg_left (sq_nonneg _))))

theorem commonWeylMeasure_neumann_entry_moment
    (V : BoundedRealPotential) (v : ℕ → ℝ)
    (hV : ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1), V t=v n)
    (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) (i : Fin 2) :
    (∫ E in Icc (-R) R,
      ‖ContinuumTransfer.transfer (fun k => (v k : ℂ)) (E : ℂ) x i 0‖^2 ∂commonWeylMeasure V) ≤
        continuumEntryMomentBound V R := by
  have hm := (robinWeylCayley V 0).compact_boundary_moment_le (commonWeylMeasure V)
    (robinWeylSolution V 0 Complex.I) (commonWeylMeasure_le_neumann V) R hR
    (fun E : ℝ => ContinuumTransfer.transfer (fun k => (v k : ℂ)) (E : ℂ) x i 0)
    (continuumTransfer_entry_continuous v x i 0)
  rw [← (robinWeylCayley V 0).compactTransfer_apply_boundaryVector v R hR x i 0] at hm
  have hp := neumann_band_pair_eq_borel_transfer V v hV R hR x hx
  fin_cases i
  · have he := congrArg (fun p : HalfLineL2×HalfLineL2 => ‖p.1‖^2) hp
    dsimp only at he
    have hn := (robinWeylCayley V 0).norm_bandEvaluationVector_le
      (boundary := .robin 0) (V := V) R hR x.toNNReal
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖boundaryLift‖*(3+2*(R+(V.bound:ℝ))))).mpr hn
    exact hm.trans (he.symm.le.trans (hs.trans (le_add_of_nonneg_right (sq_nonneg _))))
  · have he := congrArg (fun p : HalfLineL2×HalfLineL2 => ‖p.2‖^2) hp
    dsimp only at he
    have hn := (robinWeylCayley V 0).norm_bandDerivativeVector_le
      (boundary := .robin 0) (V := V) R hR x.toNNReal
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖boundaryLift‖*(2+3*(R+(V.bound:ℝ))))).mpr hn
    exact hm.trans (he.symm.le.trans (hs.trans (le_add_of_nonneg_left (sq_nonneg _))))

theorem commonWeylMeasure_continuum_entry_moment
    (V : BoundedRealPotential) (v : ℕ → ℝ)
    (hV : ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1), V t=v n)
    (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) (i j : Fin 2) :
    (∫ E in Icc (-R) R, (ContinuumTransfer.transfer v E x i j)^2 ∂commonWeylMeasure V) ≤
      continuumEntryMomentBound V R := by
  simp_rw [← continuumTransfer_entry_norm_sq]
  fin_cases j
  · exact commonWeylMeasure_neumann_entry_moment V v hV R hR x hx i
  · exact commonWeylMeasure_dirichlet_entry_moment V v hV R hR x hx i

theorem commonWeylMeasure_continuum_transfer_integrable
    (V : BoundedRealPotential) (v : ℕ → ℝ) (R x : ℝ) :
    IntegrableOn (fun E : ℝ => ‖ContinuumTransfer.transfer v E x‖^2)
      (Icc (-R) R) (commonWeylMeasure V) :=
  ((continuumTransfer_energy_continuous_scalar v x).norm.pow 2).integrableOn_Icc

theorem commonWeylMeasure_continuum_transfer_moment
    (V : BoundedRealPotential) (v : ℕ → ℝ)
    (hV : ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1), V t=v n)
    (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) :
    (∫ E in Icc (-R) R, ‖ContinuumTransfer.transfer v E x‖^2 ∂commonWeylMeasure V) ≤
      continuumMomentBound V R := by
  have hc := continuumTransfer_energy_continuous_scalar v x
  have he (i j : Fin 2) : IntegrableOn
      (fun E : ℝ => (ContinuumTransfer.transfer v E x i j)^2) (Icc (-R) R)
      (commonWeylMeasure V) :=
    (((continuous_apply j).comp ((continuous_apply i).comp hc)).pow 2).integrableOn_Icc
  have hsum : (∫ E in Icc (-R) R,
      (ContinuumTransfer.transfer v E x 0 0)^2+(ContinuumTransfer.transfer v E x 0 1)^2+
      (ContinuumTransfer.transfer v E x 1 0)^2+(ContinuumTransfer.transfer v E x 1 1)^2
        ∂commonWeylMeasure V) ≤ 4*continuumEntryMomentBound V R := by
    have hI4 := integral_add (((he 0 0).add (he 0 1)).add (he 1 0)) (he 1 1)
    have hI3 := integral_add ((he 0 0).add (he 0 1)) (he 1 0)
    have hI2 := integral_add (he 0 0) (he 0 1)
    dsimp only [Pi.add_apply] at hI4 hI3 hI2
    linarith [hI4,hI3,hI2,commonWeylMeasure_continuum_entry_moment V v hV R hR x hx 0 0,
      commonWeylMeasure_continuum_entry_moment V v hV R hR x hx 0 1,
      commonWeylMeasure_continuum_entry_moment V v hV R hR x hx 1 0,
      commonWeylMeasure_continuum_entry_moment V v hV R hR x hx 1 1]
  apply (integral_mono (commonWeylMeasure_continuum_transfer_integrable V v R x)
    (((he 0 0).add (he 0 1)).add (he 1 0) |>.add (he 1 1))
    (fun E => matrix_opNorm_sq_le_entries (ContinuumTransfer.transfer v E x))).trans
  exact hsum.trans (by unfold continuumMomentBound; linarith)

end ACInstability.Spectral
