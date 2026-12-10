module
public import ACInstability.Spectral.CauchyAnalytic
public import Mathlib.Tactic.Ring

/-! The exact Schur-complement relation between the first-site Jacobi
spectral measure and the Dirichlet measure of the shifted potential. -/

public noncomputable section
open MeasureTheory
open scoped InnerProductSpace BoundedContinuousFunction
namespace ACInstability.Spectral
open Discrete

/-- Removal of the first Jacobi site, with its original Dirichlet endpoint. -/
@[expose] def tailPotential (v : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  v.compContinuous ⟨Nat.succ, continuous_of_discreteTopology⟩

@[simp] theorem tailPotential_apply (v : ℕ →ᵇ ℝ) (n : ℕ) :
    tailPotential v n = v (n+1) := rfl

theorem shiftedJacobi_leftShift (v : ℕ →ᵇ ℝ) (z : ℂ) (u : State) :
    (jacobi (tailPotential v)-z • (1 : State →L[ℂ] State)) (leftShift u) =
      leftShift ((jacobi v-z • (1 : State →L[ℂ] State)) u) - u 0 • delta 0 := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    change jacobi (tailPotential v) (leftShift u) 0-z*(leftShift u 0) =
      leftShift ((jacobi v-z • (1 : State →L[ℂ] State)) u) 0-u 0*(delta 0 0)
    rw [jacobi_zero_coordinate, leftShift_coordinate, leftShift_coordinate,
      leftShift_coordinate]
    change u 2+(v 1 : ℂ)*u 1-z*u 1 =
      jacobi v u 1-z*u 1-u 0*(delta 0 0)
    rw [show (1 : ℕ)=0+1 by rfl, jacobi_succ_coordinate]
    simp only [delta, lp.single_apply, Pi.single_apply, ite_true]
    ring
  | succ n =>
    change jacobi (tailPotential v) (leftShift u) (n+1)-z*(leftShift u (n+1)) =
      leftShift ((jacobi v-z • (1 : State →L[ℂ] State)) u) (n+1)-u 0*(delta 0 (n+1))
    rw [jacobi_succ_coordinate, leftShift_coordinate, leftShift_coordinate,
      leftShift_coordinate, leftShift_coordinate]
    change u (n+1)+u (n+3)+(v (n+2) : ℂ)*u (n+2)-z*u (n+2) =
      jacobi v u (n+2)-z*u (n+2)-u 0*(delta 0 (n+1))
    rw [jacobi_succ_coordinate]
    simp only [delta, lp.single_apply, Pi.single_apply, Nat.succ_ne_zero,
      ite_false, mul_zero, sub_zero]

theorem discrete_resolvent_first_coordinate (v : ℕ →ᵇ ℝ) (z : ℂ) (hz : 0 < z.im) :
    operatorResolvent (jacobi v) z (delta 0) 0 = cauchyTransform (discreteMeasure v) z := by
  have h := vectorMeasure_cauchyTransform (jacobi v) (jacobi_selfAdjoint v)
    (delta 0) z hz
  simpa [delta, lp.inner_single_left, RCLike.inner_apply, discreteMeasure] using h

theorem discrete_resolvent_shift (v : ℕ →ᵇ ℝ) (z : ℂ) (hz : 0 < z.im) :
    leftShift (operatorResolvent (jacobi v) z (delta 0)) =
      -(cauchyTransform (discreteMeasure v) z) •
        (operatorResolvent (jacobi (tailPotential v)) z (delta 0)) := by
  let u := operatorResolvent (jacobi v) z (delta 0)
  let Rt := operatorResolvent (jacobi (tailPotential v)) z
  have hres : (jacobi v-z • (1 : State →L[ℂ] State)) u=delta 0 :=
    congrArg (fun T : State →L[ℂ] State => T (delta 0))
      (operatorResolvent_right_inverse (jacobi v) (jacobi_selfAdjoint v) z hz)
  have htail : (jacobi (tailPotential v)-z • (1 : State →L[ℂ] State))
      (leftShift u) = -(u 0) • delta 0 := by
    rw [shiftedJacobi_leftShift, hres, leftShift_delta_zero]
    simp
  have hinv := congrArg (fun T : State →L[ℂ] State => T (leftShift u))
    (operatorResolvent_left_inverse (jacobi (tailPotential v))
      (jacobi_selfAdjoint (tailPotential v)) z hz)
  change Rt ((jacobi (tailPotential v)-z • (1 : State →L[ℂ] State))
    (leftShift u))=leftShift u at hinv
  rw [htail, map_smul] at hinv
  rw [← hinv]
  congr 1
  exact congrArg Neg.neg (discrete_resolvent_first_coordinate v z hz)

/-- The Schur relation uses the `t-z` convention. Both Cauchy transforms are
those of actual probability spectral measures, not abstract Herglotz inputs. -/
theorem discrete_cauchy_schur (v : ℕ →ᵇ ℝ) (z : ℂ) (hz : 0 < z.im) :
    cauchyTransform (discreteMeasure v) z *
      ((v 0 : ℂ)-z-cauchyTransform (discreteMeasure (tailPotential v)) z)=1 := by
  have hzero := congrArg (fun T : State →L[ℂ] State => T (delta 0) 0)
    (operatorResolvent_right_inverse (jacobi v) (jacobi_selfAdjoint v) z hz)
  change jacobi v (operatorResolvent (jacobi v) z (delta 0)) 0-
    z*(operatorResolvent (jacobi v) z (delta 0) 0)=delta 0 0 at hzero
  rw [jacobi_zero_coordinate, discrete_resolvent_first_coordinate v z hz] at hzero
  have hfirst := congrArg (fun u : State => u 0) (discrete_resolvent_shift v z hz)
  simp only [leftShift_coordinate, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    discrete_resolvent_first_coordinate (tailPotential v) z hz] at hfirst
  rw [hfirst] at hzero
  simp only [delta, lp.single_apply, Pi.single_apply, ite_true] at hzero
  calc
    _ = -(cauchyTransform (discreteMeasure v) z)*
        cauchyTransform (discreteMeasure (tailPotential v)) z+
      (v 0 : ℂ)*cauchyTransform (discreteMeasure v) z-
      z*cauchyTransform (discreteMeasure v) z := by ring
    _ = 1 := hzero

theorem schur_im_identities (b : ℝ) (z m t : ℂ)
    (h : m*((b : ℂ)-z-t)=1) :
    m.im=‖m‖^2*(t.im+z.im) ∧
      t.im+z.im=‖(b : ℂ)-z-t‖^2*m.im := by
  have hm : m ≠ 0 := by intro he; simp [he] at h
  have hd : (b : ℂ)-z-t ≠ 0 := by intro he; simp [he] at h
  have hi : (b : ℂ)-z-t=m⁻¹ :=
    (mul_eq_one_iff_eq_inv₀ hm).mp (by simpa only [mul_comm] using h)
  have him := congrArg Complex.im hi
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.inv_im, neg_div] at him
  have hs : t.im+z.im=m.im/Complex.normSq m := by linarith
  have hmnorm : Complex.normSq m ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
  constructor
  · rw [← Complex.normSq_eq_norm_sq, hs]
    exact (mul_div_cancel₀ _ hmnorm).symm
  · have hi' : m=((b : ℂ)-z-t)⁻¹ := (mul_eq_one_iff_eq_inv₀ hd).mp h
    have him' := congrArg Complex.im hi'
    simp only [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, zero_sub] at him'
    have hs' : m.im=(t.im+z.im)/Complex.normSq ((b : ℂ)-z-t) := by
      simpa only [neg_sub, neg_neg, sub_neg_eq_add, add_comm] using him'
    rw [← Complex.normSq_eq_norm_sq, hs']
    have hd' : Complex.normSq ((b : ℂ)-z-t) ≠ 0 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
    exact (mul_div_cancel₀ _ hd').symm

end ACInstability.Spectral
