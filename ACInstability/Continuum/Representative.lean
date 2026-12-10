/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.ZeroRepresentative

/-!
Canonical actual continuous representatives of half-line `H¹` vectors.
The continuation to negative `x` is constant and equal to the true boundary
trace. On the positive half-line the representative equals the original
`L²` class almost everywhere. Uniqueness makes the construction linear.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace LinearPMap BoundedContinuousFunction

namespace ACInstability.Continuum

def boundaryLiftContinuous : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => realExponential (-1) (max x 0))
    ((realExponential_contDiff (-1)).continuous.comp (continuous_id.max continuous_const))
    1 (fun x => by
      simp only [realExponential, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      have h := le_max_right x (0:ℝ)
      nlinarith)

theorem boundaryLiftContinuous_pos (x : ℝ) (hx : 0 ≤ x) :
    boundaryLiftContinuous x = realExponential (-1) x := by
  change realExponential (-1) (max x 0) = _
  rw [max_eq_left hx]

theorem boundaryLiftContinuous_left (x : ℝ) (hx : x ≤ 0) :
    boundaryLiftContinuous x = 1 := by
  change realExponential (-1) (max x 0) = 1
  simp [max_eq_right hx, realExponential]

def chosenZeroPart (u : sobolevH1) : sobolevH10 := (sobolevH1_decomposition u).choose

theorem chosenZeroPart_eq (u : sobolevH1) :
    (u:HalfLineL2) = (chosenZeroPart u:HalfLineL2) + trace u • boundaryLift := by
  let c := (sobolevH1_decomposition u).choose_spec.choose
  have h : (u:HalfLineL2) = (chosenZeroPart u:HalfLineL2) + c • boundaryLift :=
    (sobolevH1_decomposition u).choose_spec.choose_spec
  rw [trace_of_decomposition u (chosenZeroPart u) c h]
  exact h

def continuousRepresentative (u : sobolevH1) : ℝ →ᵇ ℂ :=
  zeroRepresentative (chosenZeroPart u) + trace u • boundaryLiftContinuous

theorem continuousRepresentative_ae (u : sobolevH1) :
    continuousRepresentative u =ᵐ[halfLineMeasure] (u:HalfLineL2) := by
  let v := chosenZeroPart u
  have hu := chosenZeroPart_eq u
  filter_upwards [zeroRepresentative_ae v, boundaryLift_coeFn,
    Lp.coeFn_add (v:HalfLineL2) (trace u • boundaryLift),
    Lp.coeFn_smul (trace u) boundaryLift, ae_restrict_mem measurableSet_Ioi]
    with x hv hφ hadd hsmul hpos
  have hux : (u:HalfLineL2) x = (v:HalfLineL2) x + trace u * boundaryLift x := by
    have h := congrArg (fun w : HalfLineL2 => w x) hu
    change (u:HalfLineL2) x = ((v:HalfLineL2) + trace u • boundaryLift) x at h
    simpa only [hadd, hsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  change zeroRepresentative v x + trace u * boundaryLiftContinuous x = _
  rw [hv, boundaryLiftContinuous_pos x hpos.le, ← hφ]
  exact hux.symm

theorem continuousRepresentative_left (u : sobolevH1) (x : ℝ) (hx : x ≤ 0) :
    continuousRepresentative u x = trace u := by
  change zeroRepresentative (chosenZeroPart u) x + trace u * boundaryLiftContinuous x = _
  rw [zeroRepresentative_left _ x hx, boundaryLiftContinuous_left x hx, zero_add, mul_one]

theorem continuousRepresentative_zero (u : sobolevH1) : continuousRepresentative u 0 = trace u :=
  continuousRepresentative_left u 0 le_rfl

theorem boundedContinuous_eq_of_halfLine_ae_eq {f g : ℝ →ᵇ ℂ}
    (hfg : (f:ℝ → ℂ) =ᵐ[halfLineMeasure] g) (hleft : ∀ x ≤ 0, f x = g x) : f = g := by
  have hpos : EqOn (f:ℝ → ℂ) g (Ioi (0:ℝ)) :=
    Measure.eqOn_open_of_ae_eq hfg isOpen_Ioi f.continuous.continuousOn g.continuous.continuousOn
  ext x
  by_cases hx : 0 < x
  · exact hpos hx
  · exact hleft x (not_lt.mp hx)

theorem continuousRepresentative_add (u v : sobolevH1) :
    continuousRepresentative (u+v) = continuousRepresentative u + continuousRepresentative v := by
  apply boundedContinuous_eq_of_halfLine_ae_eq
  · filter_upwards [continuousRepresentative_ae (u+v),continuousRepresentative_ae u,
      continuousRepresentative_ae v,Lp.coeFn_add (u:HalfLineL2) (v:HalfLineL2)] with x huv hu hv hs
    change continuousRepresentative (u+v) x = continuousRepresentative u x + continuousRepresentative v x
    rw [huv]
    change ((u:HalfLineL2)+(v:HalfLineL2)) x = _
    rw [hs, Pi.add_apply, ← hu, ← hv]
  · intro x hx
    change continuousRepresentative (u+v) x = continuousRepresentative u x + continuousRepresentative v x
    rw [continuousRepresentative_left _ x hx,continuousRepresentative_left _ x hx,
      continuousRepresentative_left _ x hx,trace_add]

theorem continuousRepresentative_smul (c : ℂ) (u : sobolevH1) :
    continuousRepresentative (c • u) = c • continuousRepresentative u := by
  apply boundedContinuous_eq_of_halfLine_ae_eq
  · filter_upwards [continuousRepresentative_ae (c • u),continuousRepresentative_ae u,
      Lp.coeFn_smul c (u:HalfLineL2)] with x hcu hu hs
    change continuousRepresentative (c • u) x = c * continuousRepresentative u x
    rw [hcu]
    change (c • (u:HalfLineL2)) x = _
    rw [hs, Pi.smul_apply, smul_eq_mul, ← hu]
  · intro x hx
    change continuousRepresentative (c • u) x = c * continuousRepresentative u x
    rw [continuousRepresentative_left _ x hx,continuousRepresentative_left _ x hx,trace_smul]

def continuousRepresentativeLinear : sobolevH1 →ₗ[ℂ] (ℝ →ᵇ ℂ) where
  toFun := continuousRepresentative
  map_add' := continuousRepresentative_add
  map_smul' := continuousRepresentative_smul

/-- A zero-boundary vector's canonical representative agrees with the
representative obtained directly from the closed compact-test graph. -/
theorem continuousRepresentative_H10 (v : sobolevH10) :
    continuousRepresentative ⟨v,sobolevH10_le_H1 v.2⟩ = zeroRepresentative v := by
  apply boundedContinuous_eq_of_halfLine_ae_eq
  · exact (continuousRepresentative_ae ⟨v,sobolevH10_le_H1 v.2⟩).trans
      (zeroRepresentative_ae v).symm
  · intro x hx
    rw [continuousRepresentative_left _ x hx,trace_H10,zeroRepresentative_left _ x hx]

end ACInstability.Continuum
