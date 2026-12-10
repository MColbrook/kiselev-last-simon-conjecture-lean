module
public import ACInstability.Floquet.ForcedComparison
public import ACInstability.Floquet.WeightedTransfer
public import ACInstability.Floquet.ContinuumMonodromy

/-! Actual homogeneous initial states and the forced one-period defect for
the whole-line square-barrier operator. The all-energy real monodromy is
identified with the true measurable-coefficient IVP, including both
thresholds and all negative energies. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal BigOperators Matrix
namespace ACInstability.Floquet
open WholeLine

theorem periodicFlow_integer_base (q : ℕ) (l : ℝ) (e : ℂ) (k : ℤ) (x : ℝ) (hx : 0≤x) :
    flow (boundedContinuumPeriodicPotential q l) e ((k:ℝ)*q) x=periodicFlow q l e x := by
  apply flow_eq_of_potential_eq _ _ e _ 0 x hx
  intro s hs
  change continuumPeriodicPotential q l ((k:ℝ)*q+s)=continuumPeriodicPotential q l (0+s)
  simpa only [zero_add,add_zero,add_comm] using (continuumPeriodicPotential_periodic q l).int_mul k s

theorem periodicFlow_real_entry (q : ℕ) (hq : 2≤q) (l E : ℝ) (i j : Fin 2) :
    periodicFlow q l (E:ℂ) q i j=(continuumMonodromy q l E i j:ℂ) := by
  have hm := GeneralTransfer.map_algebraTransfer (Algebra.ofId ℝ ℂ)
    Complex.continuous_ofReal (forwardPotential (boundedContinuumPeriodicPotential q l) 0)
    E q (Nat.cast_nonneg q)
  have he := congrArg (fun M : GeneralTransfer.Mat ℂ => M i j) hm
  simp only [AlgHom.mapMatrix_apply,Matrix.map_apply] at he
  change (periodicFlow (𝕜:=ℝ) q l E q i j:ℂ)=periodicFlow (𝕜:=ℂ) q l (E:ℂ) q i j at he
  rw [periodicFlow_one_period (𝕜:=ℝ) q hq] at he
  exact he.symm

namespace WholeLine

def homogeneousState (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2) (a t : ℝ) : ℂ × ℂ :=
  let w : Fin 2 → ℂ := ![value (h2ToH1 u) a,derivativeValue u a]
  let S := weightedTransfer (forwardPotential V a) (E:ℂ) w t
  (S 0,S 1)

def homogeneousStateDerivative (V : BoundedRealPotential) (E : ℝ)
    (u : sobolevH2) (a t : ℝ) : ℂ × ℂ :=
  ((homogeneousState V E u a t).2,
    ((V (a+t):ℂ)-(E:ℂ))*(homogeneousState V E u a t).1)

theorem homogeneousState_zero (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2) (a : ℝ) :
    homogeneousState V E u a 0=canonicalState u a := by
  simp only [homogeneousState,weightedTransfer_zero,Matrix.cons_val_zero,Matrix.cons_val_one,canonicalState]

theorem homogeneousState_continuousOn (V : BoundedRealPotential) (E : ℝ)
    (u : sobolevH2) (a : ℝ) : ContinuousOn (homogeneousState V E u a) (Ici 0) := by
  let w : Fin 2 → ℂ := ![value (h2ToH1 u) a,derivativeValue u a]
  have hc := weightedTransfer_continuousOn (forwardPotential V a) (E:ℂ) w
  exact ((continuous_apply 0).comp_continuousOn hc).prodMk
    ((continuous_apply 1).comp_continuousOn hc)

theorem homogeneousStateDerivative_intervalIntegrable (V : BoundedRealPotential) (E : ℝ)
    (u : sobolevH2) (a t : ℝ) (ht : 0≤t) :
    IntervalIntegrable (homogeneousStateDerivative V E u a) volume 0 t := by
  let w : Fin 2 → ℂ := ![value (h2ToH1 u) a,derivativeValue u a]
  have h0 := weightedTransfer_integrand_intervalIntegrable (forwardPotential V a) (E:ℂ) w t ht 0
  have h1 := weightedTransfer_integrand_intervalIntegrable (forwardPotential V a) (E:ℂ) w t ht 1
  simp only [show (1:Fin 2)≠0 by decide,↓reduceIte] at h0 h1
  exact ⟨h0.1.prodMk h1.1,h0.2.prodMk h1.2⟩

theorem homogeneousState_integral (V : BoundedRealPotential) (E : ℝ)
    (u : sobolevH2) (a t : ℝ) (ht : 0≤t) :
    homogeneousState V E u a t=homogeneousState V E u a 0+
      ∫ s in (0:ℝ)..t,homogeneousStateDerivative V E u a s := by
  let w : Fin 2 → ℂ := ![value (h2ToH1 u) a,derivativeValue u a]
  have hi := homogeneousStateDerivative_intervalIntegrable V E u a t ht
  have h0 := weightedTransfer_integral_eq (forwardPotential V a) (E:ℂ) w t ht 0
  have h1 := weightedTransfer_integral_eq (forwardPotential V a) (E:ℂ) w t ht 1
  simp only [show (1:Fin 2)≠0 by decide,↓reduceIte] at h0 h1
  rw [homogeneousState_zero]
  apply Prod.ext
  · have hh := (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hi
    change (∫ s in (0:ℝ)..t,(homogeneousState V E u a s).2)=
      (∫ s in (0:ℝ)..t,homogeneousStateDerivative V E u a s).1 at hh
    change (homogeneousState V E u a t).1=value (h2ToH1 u) a+
      (∫ s in (0:ℝ)..t,homogeneousStateDerivative V E u a s).1
    rw [← hh]
    exact h0
  · have hh := (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hi
    change (∫ s in (0:ℝ)..t,((V (a+s):ℂ)-(E:ℂ))*(homogeneousState V E u a s).1)=
      (∫ s in (0:ℝ)..t,homogeneousStateDerivative V E u a s).2 at hh
    change (homogeneousState V E u a t).2=derivativeValue u a+
      (∫ s in (0:ℝ)..t,homogeneousStateDerivative V E u a s).2
    rw [← hh]
    exact h1

theorem homogeneousState_period (q : ℕ) (hq : 2≤q) (l E : ℝ) (u : sobolevH2) (k : ℤ) :
    homogeneousState (boundedContinuumPeriodicPotential q l) E u ((k:ℝ)*q) q=
      ( (continuumMonodromy q l E 0 0:ℂ)*value (h2ToH1 u) ((k:ℝ)*q)+
          (continuumMonodromy q l E 0 1:ℂ)*derivativeValue u ((k:ℝ)*q),
        (continuumMonodromy q l E 1 0:ℂ)*value (h2ToH1 u) ((k:ℝ)*q)+
          (continuumMonodromy q l E 1 1:ℂ)*derivativeValue u ((k:ℝ)*q) ) := by
  unfold homogeneousState
  simp only [weightedTransfer_eq_mulVec,Matrix.mulVec, dotProduct,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have hflow := periodicFlow_integer_base q l (E:ℂ) k q (Nat.cast_nonneg q)
  change GeneralTransfer.algebraTransfer (forwardPotential (boundedContinuumPeriodicPotential q l)
    ((k:ℝ)*q)) (E:ℂ) q=periodicFlow q l (E:ℂ) q at hflow
  rw [hflow]
  simp only [periodicFlow_real_entry q hq]

def periodDefectConstant (V : BoundedRealPotential) (E q : ℝ) : ℝ :=
  q*Real.exp (2*stateCoefficientBound V E*q)

theorem period_state_defect_sq_le (q : ℕ) (hq : 2≤q) (l E : ℝ) (u : sobolevH2) (k : ℤ) :
    ‖canonicalState u (((k:ℝ)+1)*q)-
      homogeneousState (boundedContinuumPeriodicPotential q l) E u ((k:ℝ)*q) q‖^2≤
      periodDefectConstant (boundedContinuumPeriodicPotential q l) E q*
        (∫ t in Floquet.periodCell q k,‖residual (boundedContinuumPeriodicPotential q l) E u t‖^2) := by
  have hq0 : (0:ℝ)<q := by exact_mod_cast (show 0<q from by omega)
  let V := boundedContinuumPeriodicPotential q l
  let a := (k:ℝ)*q
  have hh := state_compare_endpoint_sq_le V E u a q hq0
    (homogeneousState V E u a) (homogeneousStateDerivative V E u a)
    ((homogeneousState_continuousOn V E u a).mono (fun t ht => ht.1))
    (fun t ht => homogeneousStateDerivative_intervalIntegrable V E u a t ht.1)
    (homogeneousState_zero V E u a)
    (fun t ht => homogeneousState_integral V E u a t ht.1) (fun t ht => rfl)
  have hend : a+(q:ℝ)=((k:ℝ)+1)*q := by dsimp [a]; ring
  rw [intervalIntegral.integral_of_le (by linarith : a≤a+(q:ℝ)),hend] at hh
  exact hh

end WholeLine
end ACInstability.Floquet
