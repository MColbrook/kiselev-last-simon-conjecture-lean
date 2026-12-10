/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.WholeLineRepresentative
public import ACInstability.Continuum.RepresentativeIntegral

/-! Actual whole-line Sobolev representatives satisfy the fundamental
theorem of calculus. The differential expression and its residual below
are genuine L² vectors, so their state integral equations apply to the
domain of the self-adjoint whole-line operator, including inhomogeneous
equations with merely L² forcing. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology NNReal InnerProductSpace LinearPMap
namespace ACInstability.Floquet.WholeLine

theorem value_ae (u : sobolevH1) : value u=ᵐ[volume] (u:WholeLineL2) := by
  have htail (a : ℝ) : ∀ᵐ t : ℝ ∂volume.restrict (Ioi a),value u t=(u:WholeLineL2) t := by
    have hsource : ∀ᵐ t : ℝ ∂Continuum.halfLineMeasure,value u (a+t)=(u:WholeLineL2) (a+t) := by
      filter_upwards [Continuum.continuousRepresentative_ae (restrictH1 a u),
        coeFn_rightRestrict a (u:WholeLineL2),
        (ae_restrict_iff' measurableSet_Ioi).mpr
          (Filter.Eventually.of_forall (fun t (ht : t∈Ioi (0:ℝ)) => ht))] with t hr ht hp
      rw [value_eq_representative a u (a+t) (by have hp' : 0<t := hp;linarith),add_sub_cancel_left,hr]
      exact ht
    have hm := ae_map_iff (p:=fun t : ℝ => value u t=(u:WholeLineL2) t)
      (Continuum.add_halfLine_measurePreserving a).aemeasurable
      (measurableSet_eq_fun (value_continuous u).measurable
        (Lp.stronglyMeasurable (u:WholeLineL2)).measurable)
    rw [(Continuum.add_halfLine_measurePreserving a).map_eq] at hm
    exact hm.mpr hsource
  have hg (a : ℤ) : ∀ᵐ t : ℝ ∂volume,(a:ℝ)<t → value u t=(u:WholeLineL2) t :=
    (ae_restrict_iff' measurableSet_Ioi).mp (htail a)
  filter_upwards [ae_all_iff.mpr hg] with t ht
  obtain ⟨a,ha⟩ := exists_int_lt t
  exact ht a ha

theorem wholeLineL2_intervalIntegrable (u : WholeLineL2) (x y : ℝ) :
    IntervalIntegrable (fun t => u t) volume x y := by
  exact (((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

theorem value_ftc (u : sobolevH1) (x y : ℝ) (hxy : x≤y) :
    value u y-value u x=∫ t in x..y,(maximalDerivative u) t := by
  let g : WholeLineL2 := maximalDerivative u
  change value u y-value u x=∫ t in x..y,g t
  let b : ℝ≥0 := ⟨y-x,sub_nonneg.mpr hxy⟩
  have hb : x+(b:ℝ)=y := by change x+(y-x)=y;ring
  have h := Continuum.continuousRepresentative_ftc (restrictH1 x u) 0 b
  rw [derivative_restrictH1] at h
  change Continuum.continuousRepresentative (restrictH1 x u) b-
    Continuum.continuousRepresentative (restrictH1 x u) 0=
      ∫ t in (0:ℝ)..(b:ℝ),rightRestrict x g t at h
  have heq : (∫ t in (0:ℝ)..(b:ℝ),rightRestrict x g t)=
      ∫ t in (0:ℝ)..(b:ℝ),g (x+t) := by
    apply intervalIntegral.integral_congr_ae
    have hi := (ae_restrict_iff' measurableSet_Ioi).mp (coeFn_rightRestrict x g)
    filter_upwards [hi] with t ht htb
    exact ht (lt_of_le_of_lt (le_min le_rfl b.property) htb.1)
  rw [heq,intervalIntegral.integral_comp_add_left,add_zero,hb] at h
  rw [value_eq_representative x u y hxy,value_eq_representative x u x le_rfl]
  change Continuum.continuousRepresentative (restrictH1 x u) (y-x)-
    Continuum.continuousRepresentative (restrictH1 x u) 0=∫ t in x..y,g t at h
  simpa only [sub_self] using h

theorem value_h2_integral (u : sobolevH2) (x y : ℝ) (hxy : x≤y) :
    value (h2ToH1 u) y-value (h2ToH1 u) x=
      ∫ t in x..y,derivativeValue u t := by
  rw [value_ftc _ x y hxy]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(value_ae (h2FirstDerivative u)).symm] with t ht _
  exact ht

def differentialExpression (V : BoundedRealPotential) (u : sobolevH2) : WholeLineL2 :=
  -h2SecondDerivative u+V.operator u

theorem schrodinger_eq_differentialExpression (V : BoundedRealPotential) (u : sobolevH2) :
    schrodinger V ⟨u,(schrodinger_domain V).symm ▸ u.2⟩=differentialExpression V u :=
  schrodinger_action_of_weak V u (h2FirstDerivative u) (h2SecondDerivative u)
    (h2_hasWeakDerivative u) (h2_first_hasWeakDerivative u) _

def residual (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2) : WholeLineL2 :=
  differentialExpression V u-(E:ℂ) • (u:WholeLineL2)

theorem secondDerivative_eq_residual (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2) :
    h2SecondDerivative u=V.operator u-(E:ℂ) • (u:WholeLineL2)-residual V E u := by
  unfold residual differentialExpression
  module

theorem residual_state_integral (V : BoundedRealPotential) (E : ℝ) (u : sobolevH2)
    (x y : ℝ) (hxy : x≤y) :
    (value (h2ToH1 u) y-value (h2ToH1 u) x=∫ t in x..y,derivativeValue u t) ∧
    (derivativeValue u y-derivativeValue u x=
      ∫ t in x..y,((V t:ℂ)-(E:ℂ))*value (h2ToH1 u) t-residual V E u t) := by
  refine ⟨value_h2_integral u x y hxy,?_⟩
  rw [derivativeValue,derivativeValue,value_ftc _ x y hxy]
  have heq : (fun t => (h2SecondDerivative u) t)=ᵐ[volume]
      (fun t => ((V t:ℂ)-(E:ℂ))*value (h2ToH1 u) t-residual V E u t) := by
    have hs := Lp.coeFn_sub (V.operator u-(E:ℂ) • (u:WholeLineL2)) (residual V E u)
    filter_upwards [hs,Lp.coeFn_sub (V.operator u) ((E:ℂ) • (u:WholeLineL2)),
      Lp.coeFn_smul (E:ℂ) (u:WholeLineL2),V.coeFn_operator u,value_ae (h2ToH1 u)]
      with t hs ht hm hv hu
    rw [secondDerivative_eq_residual V E u,hs]
    change (V.operator u-(E:ℂ) • (u:WholeLineL2)) t-residual V E u t=_
    rw [ht]
    change V.operator u t-((E:ℂ) • (u:WholeLineL2)) t-residual V E u t=_
    rw [hm,hv]
    change (V t:ℂ)*(u:WholeLineL2) t-(E:ℂ)*(u:WholeLineL2) t-residual V E u t=_
    change value (h2ToH1 u) t=(u:WholeLineL2) t at hu
    rw [← hu]
    ring
  apply intervalIntegral.integral_congr_ae
  filter_upwards [heq] with t ht _
  exact ht
end ACInstability.Floquet.WholeLine
