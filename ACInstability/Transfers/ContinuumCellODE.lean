/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Transfers.ContinuumPiecewise
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Closed-cell uniqueness and propagation for the actual scalar ODE.
The differential equation is only required inside each cell; both state
components are required to be continuous at the endpoints. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set NormedSpace
open scoped Matrix Matrix.Norms.Operator

namespace ACInstability.ContinuumTransfer

variable {𝕜 : Type*} [RCLike 𝕜]

theorem matrix_eq_constantTransfer_on_Icc (v E : 𝕜) (F : ℝ → Mat 𝕜)
    (a b : ℝ) (hFc : ContinuousOn F (Icc a b))
    (hF : ∀ s ∈ Ioo a b, HasDerivAt F (generator v E * F s) s)
    (x : ℝ) (hx : x ∈ Icc a b) :
    F x = constantTransfer v E (x-a) * F a := by
  let A := generator v E
  let G : ℝ → Mat 𝕜 := fun s => exp ((s-a) • (-A)) * F s
  have hGc : ContinuousOn G (Icc a x) := by
    apply ContinuousOn.mul _ (hFc.mono (fun _ hs => ⟨hs.1,hs.2.trans hx.2⟩))
    exact (NormedSpace.exp_continuous.comp
      ((continuous_id.sub continuous_const).smul continuous_const)).continuousOn
  have hG (s : ℝ) (hs : s ∈ Ioo a x) : HasDerivAt G 0 s := by
    have hd := (hasDerivAt_exp_smul_const (-A) (s-a)).scomp s
      ((hasDerivAt_id s).sub_const a)
    have hh := hd.mul (hF s ⟨hs.1,hs.2.trans_le hx.2⟩)
    change HasDerivAt (fun t => exp ((t-a) • (-A)) * F t) _ s at hh
    simpa only [G,A,one_smul,Function.comp_def,id_eq,mul_assoc,mul_neg,neg_mul,
      neg_add_cancel] using hh
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hGc hG
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0:Mat 𝕜))
      MeasureTheory.volume a x)
  have hval : G x = F a := by
    apply sub_eq_zero.mp
    simpa [G] using hh.symm
  have hmul := congrArg (fun M => constantTransfer v E (x-a) * M) hval
  have hn : exp ((x-a) • (-A)) = constantTransfer v E (-(x-a)) := by
    change exp ((x-a) • (-A)) = exp ((-(x-a)) • A)
    congr 1
    module
  simpa only [G,hn,← mul_assoc,constantTransfer_mul_neg,one_mul] using hmul

theorem state_eq_constantTransfer_on_Icc (v E : 𝕜) (F G : ℝ → 𝕜)
    (a b : ℝ) (hFc : ContinuousOn F (Icc a b)) (hGc : ContinuousOn G (Icc a b))
    (hF : ∀ s ∈ Ioo a b, HasDerivAt F (G s) s)
    (hG : ∀ s ∈ Ioo a b, HasDerivAt G ((v-E)*F s) s)
    (x : ℝ) (hx : x ∈ Icc a b) :
    ![F x,G x] = constantTransfer v E (x-a) *ᵥ ![F a,G a] := by
  let X : ℝ → Mat 𝕜 := fun s => !![F s,0;G s,0]
  have assemble (f g : 𝕜) :
      f • (!![1,0;0,0] : Mat 𝕜) + g • !![0,0;1,0] = !![f,0;g,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hXc : ContinuousOn X (Icc a b) := by
    have hh := (hFc.smul (continuousOn_const : ContinuousOn
      (fun _ : ℝ => (!![1,0;0,0] : Mat 𝕜)) (Icc a b))).add
      (hGc.smul (continuousOn_const : ContinuousOn
      (fun _ : ℝ => (!![0,0;1,0] : Mat 𝕜)) (Icc a b)))
    change ContinuousOn (fun s => F s • (!![1,0;0,0] : Mat 𝕜) +
      G s • !![0,0;1,0]) _ at hh
    simpa only [assemble] using hh
  have hX (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt X (generator v E * X s) s := by
    have hh := hasDerivAt_finTwoMatrix (hF s hs) (hasDerivAt_const s (0:𝕜))
      (hG s hs) (hasDerivAt_const s (0:𝕜))
    have he : generator v E * X s = !![G s,0;(v-E)*F s,0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [generator,X,Matrix.mul_apply,Fin.sum_univ_two]
    rw [he]
    exact hh
  have hh := matrix_eq_constantTransfer_on_Icc v E X a b hXc hX x hx
  ext i
  have hi := congrArg (fun M : Mat 𝕜 => M i 0) hh
  fin_cases i <;> simpa [X,Matrix.mul_apply,Matrix.mulVec,Fin.sum_univ_two,
    Matrix.vecHead,Matrix.vecTail] using hi

theorem state_eq_endpointTransfer (v : ℕ → 𝕜) (E : 𝕜) (F G : ℝ → 𝕜)
    (hFc : ContinuousOn F (Ici (0:ℝ))) (hGc : ContinuousOn G (Ici (0:ℝ)))
    (hF : ∀ n : ℕ, ∀ s ∈ Ioo (n:ℝ) (n+1), HasDerivAt F (G s) s)
    (hG : ∀ n : ℕ, ∀ s ∈ Ioo (n:ℝ) (n+1), HasDerivAt G ((v n-E)*F s) s)
    (n : ℕ) :
    ![F n,G n] = endpointTransfer v E n *ᵥ ![F 0,G 0] := by
  induction n with
  | zero => simp [endpointTransfer]
  | succ n ih =>
    have hsub : Icc (n:ℝ) (n+1) ⊆ Ici (0:ℝ) :=
      fun s hs => (Nat.cast_nonneg n).trans hs.1
    have hh := state_eq_constantTransfer_on_Icc (v n) E F G n (n+1)
      (hFc.mono hsub) (hGc.mono hsub) (hF n) (hG n) (n+1)
      ⟨by linarith,le_rfl⟩
    have hd : (n:ℝ)+1-n=1 := by ring
    rw [hd,ih] at hh
    simpa only [Nat.cast_add,Nat.cast_one,endpointTransfer] using
      hh.trans (Matrix.mulVec_mulVec (![F 0,G 0]) (constantTransfer (v n) E 1)
        (endpointTransfer v E n))

theorem state_eq_transfer (v : ℕ → 𝕜) (E : 𝕜) (F G : ℝ → 𝕜)
    (hFc : ContinuousOn F (Ici (0:ℝ))) (hGc : ContinuousOn G (Ici (0:ℝ)))
    (hF : ∀ n : ℕ, ∀ s ∈ Ioo (n:ℝ) (n+1), HasDerivAt F (G s) s)
    (hG : ∀ n : ℕ, ∀ s ∈ Ioo (n:ℝ) (n+1), HasDerivAt G ((v n-E)*F s) s)
    (x : ℝ) (hx : 0 ≤ x) :
    ![F x,G x] = transfer v E x *ᵥ ![F 0,G 0] := by
  let n := Nat.floor x
  have hxn : x ∈ Icc (n:ℝ) (n+1) := ⟨Nat.floor_le hx,(Nat.lt_floor_add_one x).le⟩
  have hsub : Icc (n:ℝ) (n+1) ⊆ Ici (0:ℝ) :=
    fun s hs => (Nat.cast_nonneg n).trans hs.1
  have hh := state_eq_constantTransfer_on_Icc (v n) E F G n (n+1)
    (hFc.mono hsub) (hGc.mono hsub) (hF n) (hG n) x hxn
  rw [hh,state_eq_endpointTransfer v E F G hFc hGc hF hG n]
  exact Matrix.mulVec_mulVec (![F 0,G 0]) (constantTransfer (v n) E (x-n))
    (endpointTransfer v E n)

end ACInstability.ContinuumTransfer
