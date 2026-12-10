module
public import ACInstability.Spectral.BandRieszODE
public import ACInstability.Spectral.BandInitialVectors
public import ACInstability.Spectral.CompactTransfer
public import ACInstability.Spectral.ContinuumEnergy

/-! Actual spatial evaluation vectors equal the Borel transfer of their
proved boundary data. The constant-cell hypothesis is explicit and is
satisfied by the paper's actual step potentials. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped InnerProductSpace LinearPMap Matrix Matrix.Norms.Operator
namespace ACInstability.Continuum
open ACInstability.Spectral

namespace CayleyRealization
variable {boundary : LeftBoundary} {V : BoundedRealPotential}
  (C : CayleyRealization (schrodinger boundary V))

theorem band_pair_eq_borel_transfer (v : ℕ → ℝ)
    (hV : ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1), V t=v n)
    (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) :
    (C.bandEvaluationVectorReal R hR x,C.bandDerivativeVectorReal R hR x)=
      (C.bandBorelHom R hR (compactTransfer v R x 0 0) (C.bandEvaluationVectorReal R hR 0)+
        C.bandBorelHom R hR (compactTransfer v R x 0 1) (C.bandDerivativeVectorReal R hR 0),
       C.bandBorelHom R hR (compactTransfer v R x 1 0) (C.bandEvaluationVectorReal R hR 0)+
        C.bandBorelHom R hR (compactTransfer v R x 1 1) (C.bandDerivativeVectorReal R hR 0)) := by
  apply pair_eq_borel_transfer C v R hR
    (C.bandEvaluationVectorReal R hR) (C.bandDerivativeVectorReal R hR)
    (C.bandEvaluationVectorReal_continuous R hR).continuousOn
    (C.bandDerivativeVectorReal_continuous R hR).continuousOn _ _ x hx
  · intro n s hs
    exact C.bandEvaluationVectorReal_hasDerivAt R hR s ((Nat.cast_nonneg n).trans_lt hs.1)
  · intro n s hs
    exact C.bandDerivativeVectorReal_hasDerivAt_on_cell R hR
      ⟨(n:ℝ),Nat.cast_nonneg n⟩ ⟨(n:ℝ)+1,by positivity⟩ (v n) (hV n) s hs

end CayleyRealization

theorem dirichlet_band_pair_eq_borel_transfer
    (V : BoundedRealPotential) (v : ℕ → ℝ)
    (hV : ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1), V t=v n)
    (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) :
    ((weylCayley V).bandEvaluationVectorReal (boundary := .dirichlet) (V := V) R hR x,
      (weylCayley V).bandDerivativeVectorReal (boundary := .dirichlet) (V := V) R hR x)=
      ((weylCayley V).bandBorelHom R hR (compactTransfer v R x 0 1)
        ((weylCayley V).bandBoundaryVector R hR (weylSolution V Complex.I)),
       (weylCayley V).bandBorelHom R hR (compactTransfer v R x 1 1)
        ((weylCayley V).bandBoundaryVector R hR (weylSolution V Complex.I))) := by
  have h := (weylCayley V).band_pair_eq_borel_transfer
    (boundary := .dirichlet) (V := V) v hV R hR x hx
  simpa only [CayleyRealization.bandEvaluationVectorReal,CayleyRealization.bandDerivativeVectorReal,
    Real.toNNReal_zero,dirichlet_bandEvaluationVector_zero,dirichlet_bandDerivativeVector_zero,
    map_zero,zero_add] using h

theorem neumann_band_pair_eq_borel_transfer
    (V : BoundedRealPotential) (v : ℕ → ℝ)
    (hV : ∀ n : ℕ, ∀ t∈Ioo (n:ℝ) (n+1), V t=v n)
    (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : 0 ≤ x) :
    ((robinWeylCayley V 0).bandEvaluationVectorReal (boundary := .robin 0) (V := V) R hR x,
      (robinWeylCayley V 0).bandDerivativeVectorReal (boundary := .robin 0) (V := V) R hR x)=
      ((robinWeylCayley V 0).bandBorelHom R hR (compactTransfer v R x 0 0)
        ((robinWeylCayley V 0).bandBoundaryVector R hR (robinWeylSolution V 0 Complex.I)),
       (robinWeylCayley V 0).bandBorelHom R hR (compactTransfer v R x 1 0)
        ((robinWeylCayley V 0).bandBoundaryVector R hR (robinWeylSolution V 0 Complex.I))) := by
  have h := (robinWeylCayley V 0).band_pair_eq_borel_transfer
    (boundary := .robin 0) (V := V) v hV R hR x hx
  simpa only [CayleyRealization.bandEvaluationVectorReal,CayleyRealization.bandDerivativeVectorReal,
    Real.toNNReal_zero,robin_bandEvaluationVector_zero,robin_bandDerivativeVector_zero,
    zero_smul,map_zero,add_zero] using h

end ACInstability.Continuum

namespace ACInstability.Continuum.CayleyRealization
open ACInstability.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} (C : CayleyRealization A)

theorem compactTransfer_apply_boundaryVector (v : ℕ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (x : ℝ) (i j : Fin 2) (u : H) :
    C.bandBorelHom R hR (compactTransfer v R x i j) (C.bandBoundaryVector R hR u)=
      C.bandMultiplier R (fun E : ℝ => ContinuumTransfer.transfer (fun k => (v k : ℂ)) (E : ℂ) x i j)
        (continuumTransfer_entry_continuous v x i j) (C.bandBoundaryVector R hR u) := by
  have hg : compactTransfer v R x i j=
      ⟨fun E : Icc (-R) R => ContinuumTransfer.transfer (fun k => (v k : ℂ)) (E.1 : ℂ) x i j,
        (continuumTransfer_entry_continuous v x i j).comp continuous_subtype_val⟩ := by
    ext E
    exact compactTransfer_apply v R x E i j
  rw [hg]
  exact C.bandBorelHom_apply_bandBoundaryVector R hR
    (fun E : ℝ => ContinuumTransfer.transfer (fun k => (v k : ℂ)) (E : ℂ) x i j)
    (continuumTransfer_entry_continuous v x i j) u

end ACInstability.Continuum.CayleyRealization
