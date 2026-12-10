/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.WholeLineOperator
public import ACInstability.Continuum.RepresentativeTranslation
public import ACInstability.Continuum.RepresentativeFTC

/-! Canonical whole-line Sobolev values, obtained from the true endpoint
trace on every translated positive tail. Restriction compatibility proves
that these are genuine continuous (and H² continuously differentiable)
representatives, without a chosen boundary condition. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology NNReal InnerProductSpace LinearPMap
namespace ACInstability.Floquet.WholeLine

def h2ToH1 : sobolevH2→ₗ[ℂ]sobolevH1 :=
  Submodule.inclusion (Continuum.pmapMul_domain_le maximalDerivative maximalDerivative)

theorem h2_derivative_mem_H1 (u : sobolevH2) : maximalDerivative (h2ToH1 u)∈sobolevH1 := by
  obtain ⟨hu,hg⟩ := (Continuum.mem_domain_pmapMul_iff maximalDerivative maximalDerivative
    (u:WholeLineL2)).mp u.2
  exact hg

def h2FirstDerivative : sobolevH2→ₗ[ℂ]sobolevH1 where
  toFun u := ⟨maximalDerivative (h2ToH1 u),h2_derivative_mem_H1 u⟩
  map_add' u v := by
    apply Subtype.ext
    change maximalDerivative.toFun (h2ToH1 (u+v))=_
    rw [map_add,map_add]
    rfl
  map_smul' c u := by
    apply Subtype.ext
    change maximalDerivative.toFun (h2ToH1 (c • u))=_
    rw [map_smul,map_smul]
    rfl

def h2SecondDerivative : sobolevH2→ₗ[ℂ]WholeLineL2 :=
  maximalDerivative.toFun.comp h2FirstDerivative

theorem h2_hasWeakDerivative (u : sobolevH2) :
    HasWeakDerivative (u:WholeLineL2) (h2FirstDerivative u:WholeLineL2) :=
  maximalDerivative_hasWeakDerivative (h2ToH1 u)

theorem h2_first_hasWeakDerivative (u : sobolevH2) :
    HasWeakDerivative (h2FirstDerivative u:WholeLineL2) (h2SecondDerivative u) :=
  maximalDerivative_hasWeakDerivative (h2FirstDerivative u)

def restrictH1 (a : ℝ) : sobolevH1→ₗ[ℂ]Continuum.sobolevH1 where
  toFun u := ⟨rightRestrict a u,(Continuum.mem_sobolevH1_iff _).mpr
    ⟨rightRestrict a (maximalDerivative u),(maximalDerivative_hasWeakDerivative u).rightRestrict a⟩⟩
  map_add' u v := Subtype.ext ((rightRestrict a).map_add u v)
  map_smul' c u := Subtype.ext ((rightRestrict a).map_smul c u)

theorem derivative_restrictH1 (a : ℝ) (u : sobolevH1) :
    Continuum.maximalDerivative (restrictH1 a u)=rightRestrict a (maximalDerivative u) :=
  (Continuum.maximalDerivative_hasWeakDerivative (restrictH1 a u)).unique
    ((maximalDerivative_hasWeakDerivative u).rightRestrict a)

def restrictH2 (a : ℝ) : sobolevH2→ₗ[ℂ]Continuum.sobolevH2 where
  toFun u := ⟨rightRestrict a u,(Continuum.mem_sobolevH2_iff _).mpr
    ⟨rightRestrict a (h2FirstDerivative u:WholeLineL2),rightRestrict a (h2SecondDerivative u),
      (h2_hasWeakDerivative u).rightRestrict a,(h2_first_hasWeakDerivative u).rightRestrict a⟩⟩
  map_add' u v := Subtype.ext ((rightRestrict a).map_add u v)
  map_smul' c u := Subtype.ext ((rightRestrict a).map_smul c u)

theorem restrictH1_h2ToH1 (a : ℝ) (u : sobolevH2) :
    restrictH1 a (h2ToH1 u)=Continuum.h2ToH1 (restrictH2 a u) := rfl

theorem restrictH1_h2FirstDerivative (a : ℝ) (u : sobolevH2) :
    restrictH1 a (h2FirstDerivative u)=Continuum.h2FirstDerivative (restrictH2 a u) := by
  apply Subtype.ext
  change rightRestrict a (maximalDerivative (h2ToH1 u))=
    Continuum.maximalDerivative (Continuum.h2ToH1 (restrictH2 a u))
  rw [← restrictH1_h2ToH1,derivative_restrictH1]

theorem rightRestrict_add (a : ℝ) (b : ℝ≥0) (u : WholeLineL2) :
    Continuum.rightShiftL2 b (rightRestrict a u)=rightRestrict (a+b) u := by
  apply Lp.ext
  have hi := (Continuum.add_halfLine_quasiMeasurePreserving b).ae_eq_comp (coeFn_rightRestrict a u)
  filter_upwards [Continuum.coeFn_rightShiftL2 b (rightRestrict a u),
    coeFn_rightRestrict (a+b) u,hi] with t hs ht hi
  change rightRestrict a u ((b:ℝ)+t)=u (a+((b:ℝ)+t)) at hi
  rw [hs,ht,hi]
  congr 1
  ring

theorem restrictH1_add (a : ℝ) (b : ℝ≥0) (u : sobolevH1) :
    Continuum.rightShiftH1 b (restrictH1 a u)=restrictH1 (a+b) u :=
  Subtype.ext (rightRestrict_add a b u)

def value (u : sobolevH1) (x : ℝ) : ℂ := Continuum.trace (restrictH1 x u)

theorem value_eq_representative (a : ℝ) (u : sobolevH1) (x : ℝ) (hax : a≤x) :
    value u x=Continuum.continuousRepresentative (restrictH1 a u) (x-a) := by
  let b : ℝ≥0 := ⟨x-a,sub_nonneg.mpr hax⟩
  have hb : a+(b:ℝ)=x := by change a+(x-a)=x;ring
  have h := Continuum.traceAt_eq_continuousRepresentative b (restrictH1 a u)
  change Continuum.trace (Continuum.rightShiftH1 b (restrictH1 a u))=_ at h
  rw [restrictH1_add,hb] at h
  exact h

theorem value_continuous (u : sobolevH1) : Continuous (value u) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let a := x-1
  have ha : a<x := by dsimp [a];linarith
  have hc : Continuous (fun t : ℝ =>
      Continuum.continuousRepresentative (restrictH1 a u) (t-a)) :=
    (Continuum.continuousRepresentative (restrictH1 a u)).continuous.comp
      (continuous_id.sub continuous_const)
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ha] with t ht
  exact value_eq_representative a u t ht.le

def derivativeValue (u : sobolevH2) (x : ℝ) : ℂ := value (h2FirstDerivative u) x

theorem value_h2_hasDerivAt (u : sobolevH2) (x : ℝ) :
    HasDerivAt (value (h2ToH1 u)) (derivativeValue u x) x := by
  let a := x-1
  have hax : a<x := by dsimp [a];linarith
  have hd := (Continuum.continuousRepresentative_h2_hasDerivAt (restrictH2 a u)
    (x-a) (sub_pos.mpr hax)).scomp x ((hasDerivAt_id x).sub_const a)
  have hd' : HasDerivAt (fun t : ℝ =>
      Continuum.continuousRepresentative (Continuum.h2ToH1 (restrictH2 a u)) (t-a))
      (derivativeValue u x) x := by
    have hv := value_eq_representative a (h2FirstDerivative u) x hax.le
    rw [restrictH1_h2FirstDerivative] at hv
    simpa only [Function.comp_def,one_smul,id_eq,← hv,derivativeValue] using hd
  apply hd'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hax] with t ht
  rw [← restrictH1_h2ToH1]
  exact value_eq_representative a (h2ToH1 u) t ht.le
end ACInstability.Floquet.WholeLine
