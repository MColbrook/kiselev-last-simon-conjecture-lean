module
public import ACInstability.SubmissionDefinitions
public import ACInstability.Operators.DiscreteBoundary

/-! Identification of the literal coordinate graph in the Mathlib-only
Challenge with the actual bounded self-adjoint Jacobi operator. -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BoundedContinuousFunction
namespace ACInstability.Palomar

def discreteBoundaryOfOption : Option ℝ→Discrete.LeftBoundary
  | none => .firstSiteZero
  | some b => .robin b

theorem latticeBoundaryPotential_actual (v : ℕ→ᵇℝ) (β : Option ℝ) (n : ℕ) :
    Discrete.boundaryPotential v (discreteBoundaryOfOption β) n=
      latticeBoundaryPotential (v:ℕ→ℝ) β n := by
  cases β with
  | none => rfl
  | some b =>
    cases n with
    | zero => simp [Discrete.boundaryPotential,discreteBoundaryOfOption,latticeBoundaryPotential]
    | succ n => simp [Discrete.boundaryPotential,discreteBoundaryOfOption,latticeBoundaryPotential]

theorem jacobiGraph_actual (v : ℕ→ᵇℝ) (β : Option ℝ) (u f : LatticeSpace) :
    jacobiGraph (v:ℕ→ℝ) β u f ↔ Discrete.boundaryJacobi v (discreteBoundaryOfOption β) u=f := by
  change jacobiGraph (v:ℕ→ℝ) β u f ↔
    Discrete.jacobi (Discrete.boundaryPotential v (discreteBoundaryOfOption β)) u=f
  constructor
  · intro h
    apply lp.ext
    funext n
    cases n with
    | zero =>
      rw [Discrete.jacobi_zero_coordinate,latticeBoundaryPotential_actual]
      exact h.1.symm
    | succ n =>
      rw [Discrete.jacobi_succ_coordinate,latticeBoundaryPotential_actual]
      exact (h.2 n).symm
  · intro h
    have h0 := congrArg (fun a : LatticeSpace => a 0) h
    have hs (n : ℕ) := congrArg (fun a : LatticeSpace => a (n+1)) h
    rw [Discrete.jacobi_zero_coordinate,latticeBoundaryPotential_actual] at h0
    constructor
    · exact h0.symm
    · intro n
      have hn := hs n
      rw [Discrete.jacobi_succ_coordinate,latticeBoundaryPotential_actual] at hn
      exact hn.symm
end ACInstability.Palomar
