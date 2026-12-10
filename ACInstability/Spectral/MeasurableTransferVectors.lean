/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Spectral.MeasurableCompactTransfer
public import ACInstability.Spectral.BandInitialVectors

/-! Actual boundary data and transfer columns for every bounded measurable
potential, using the proved generic Borel transfer identity. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped LinearPMap
namespace ACInstability.Continuum
open ACInstability.Spectral

theorem general_dirichlet_band_pair_eq_borel_transfer (V : BoundedRealPotential)
    (R : ℝ) (hR : 0≤R) (x : ℝ) (hx : 0≤x) :
    ((weylCayley V).bandEvaluationVectorReal (boundary:=.dirichlet) (V:=V) R hR x,
      (weylCayley V).bandDerivativeVectorReal (boundary:=.dirichlet) (V:=V) R hR x)=
      ((weylCayley V).bandBorelHom R hR (generalCompactTransfer V R x 0 1)
        ((weylCayley V).bandBoundaryVector R hR (weylSolution V Complex.I)),
       (weylCayley V).bandBorelHom R hR (generalCompactTransfer V R x 1 1)
        ((weylCayley V).bandBoundaryVector R hR (weylSolution V Complex.I))) := by
  have h := (weylCayley V).band_pair_eq_general_borel_transfer
    (boundary:=.dirichlet) (V:=V) R hR x hx
  simpa only [CayleyRealization.bandEvaluationVectorReal,CayleyRealization.bandDerivativeVectorReal,
    Real.toNNReal_zero,dirichlet_bandEvaluationVector_zero,dirichlet_bandDerivativeVector_zero,
    map_zero,zero_add] using h

theorem general_neumann_band_pair_eq_borel_transfer (V : BoundedRealPotential)
    (R : ℝ) (hR : 0≤R) (x : ℝ) (hx : 0≤x) :
    ((robinWeylCayley V 0).bandEvaluationVectorReal (boundary:=.robin 0) (V:=V) R hR x,
      (robinWeylCayley V 0).bandDerivativeVectorReal (boundary:=.robin 0) (V:=V) R hR x)=
      ((robinWeylCayley V 0).bandBorelHom R hR (generalCompactTransfer V R x 0 0)
        ((robinWeylCayley V 0).bandBoundaryVector R hR (robinWeylSolution V 0 Complex.I)),
       (robinWeylCayley V 0).bandBorelHom R hR (generalCompactTransfer V R x 1 0)
        ((robinWeylCayley V 0).bandBoundaryVector R hR (robinWeylSolution V 0 Complex.I))) := by
  have h := (robinWeylCayley V 0).band_pair_eq_general_borel_transfer
    (boundary:=.robin 0) (V:=V) R hR x hx
  simpa only [CayleyRealization.bandEvaluationVectorReal,CayleyRealization.bandDerivativeVectorReal,
    Real.toNNReal_zero,robin_bandEvaluationVector_zero,robin_bandDerivativeVector_zero,
    zero_smul,map_zero,add_zero] using h

namespace CayleyRealization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H→ₗ.[ℂ]H} (C : CayleyRealization A)

theorem generalCompactTransfer_apply_boundaryVector (V : BoundedRealPotential)
    (R : ℝ) (hR : 0≤R) (x : ℝ) (hx : 0≤x) (i j : Fin 2) (u : H) :
    C.bandBorelHom R hR (generalCompactTransfer V R x i j) (C.bandBoundaryVector R hR u)=
      C.bandMultiplier R (fun E : ℝ => GeneralTransfer.algebraTransfer V (E:ℂ) x i j)
        (general_transfer_complex_entry_continuous V x hx i j) (C.bandBoundaryVector R hR u) := by
  have hg : generalCompactTransfer V R x i j=
      ⟨fun E : Icc (-R) R => GeneralTransfer.algebraTransfer V (E.1:ℂ) x i j,
        (general_transfer_complex_entry_continuous V x hx i j).comp continuous_subtype_val⟩ := by
    ext E
    exact generalCompactTransfer_apply V R x hx E i j
  rw [hg]
  exact C.bandBorelHom_apply_bandBoundaryVector R hR
    (fun E : ℝ => GeneralTransfer.algebraTransfer V (E:ℂ) x i j)
    (general_transfer_complex_entry_continuous V x hx i j) u

end CayleyRealization
end ACInstability.Continuum
