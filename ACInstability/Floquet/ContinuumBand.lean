/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.ContinuumBlochData
public import ACInstability.Floquet.CutoffEstimates
public import ACInstability.Floquet.PacketWeyl

/-! Every discriminant band energy is in the actual ordinary whole-line
Schrödinger spectrum. The proof constructs genuine weak-H² compact packets,
normalizes them, and applies the bounded-inverse Weyl criterion. Both band
edges and every real energy are included. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace LinearPMap
namespace ACInstability.Floquet.WholeLine

theorem mem_schrodingerSpectrum_of_band (q : ℕ) (hq : 2≤q) (l E : ℝ)
    (hband : |continuumHalfTrace q l E|≤1) :
    (E:ℂ)∈Continuum.pmapSpectrum (schrodinger (boundedContinuumPeriodicPotential q l)) := by
  obtain ⟨z,w,C,hz,hw,hC,heigen,hmu,hbound⟩ := continuum_bloch_profile_data q hq l E hband
  let V := boundedContinuumPeriodicPotential q l
  let F := continuumBlochValue q l E w
  let G := continuumBlochDerivative q l E w
  let mu := continuumBlochCellMass q l E w
  have hAF (a b : ℝ) : AbsolutelyContinuousOnInterval F a b :=
    continuumBlochValue_locally_ac q l E w a b
  have hAG (a b : ℝ) : AbsolutelyContinuousOnInterval G a b :=
    continuumBlochDerivative_locally_ac q l E w a b
  let hF : Continuous F := continuous_of_locally_ac F hAF
  let hG : Continuous G := continuous_of_locally_ac G hAG
  have hODE : ∀ᵐ x : ℝ,0<x → HasDerivAt F (G x) x ∧
      HasDerivAt G (((V x:ℂ)-(E:ℂ))*F x) x :=
    continuumBlochState_hasDerivAt_ae q l E w
  obtain ⟨B,hB,hErr⟩ := cutoffError_uniform_L2_bound F G C hC.le
    (fun x hx => (hbound x hx).1) (fun x hx => (hbound x hx).2)
  let L : ℕ→ℝ := fun N => ((N+3:ℕ):ℝ)*q
  have hL (N : ℕ) : 2≤L N := by
    have hqR : (2:ℝ)≤q := by exact_mod_cast hq
    have hN : (0:ℝ)≤N := Nat.cast_nonneg N
    dsimp only [L]
    push_cast
    nlinarith
  choose hd hAction using fun N : ℕ =>
    cutoffPacket_domain_action V E (L N) (hL N) F G hF hG hAF hAG hODE
  let P : ℕ→(schrodinger V).domain := fun N => ⟨cutoffPacket (L N) F hF,hd N⟩
  apply mem_pmapSpectrum_of_growing_packets (schrodinger_selfAdjoint V) E P mu B hmu
  · intro N
    exact cutoffPacket_norm_sq_lower q N hq F hF mu
      (continuumBlochValue_integral_core q hq l E z hz w heigen N)
  · intro N
    exact hErr (L N) (hL N)
      (schrodinger V (P N)-(E:ℂ) • (P N:WholeLineL2)) (hAction N)
end ACInstability.Floquet.WholeLine
