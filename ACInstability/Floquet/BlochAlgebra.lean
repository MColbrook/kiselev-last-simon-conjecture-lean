module
public import ACInstability.Floquet.Periodic
public import ACInstability.Essential.DiscretePackets
public import Mathlib.Tactic.LinearCombination

/-! Actual unit-modulus Bloch multipliers and nonzero complex cell states,
including both discriminant band edges. No diagonalizability is required. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology Matrix
namespace ACInstability.Floquet

def complexMatrix (A : Transfer.Mat2) : Matrix (Fin 2) (Fin 2) ℂ :=
  A.map (fun x => (x:ℂ))

def complexAction (A : Transfer.Mat2) (w : Fin 2 → ℂ) : Fin 2 → ℂ := complexMatrix A *ᵥw

theorem complexAction_one (w : Fin 2 → ℂ) : complexAction 1 w=w := by
  ext i
  fin_cases i <;> simp [complexAction,complexMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem complexAction_mul (A B : Transfer.Mat2) (w : Fin 2 → ℂ) :
    complexAction (A*B) w=complexAction A (complexAction B w) := by
  ext i
  fin_cases i <;> simp [complexAction,complexMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Matrix.mul_apply] <;> ring

theorem complexAction_smul (A : Transfer.Mat2) (z : ℂ) (w : Fin 2 → ℂ) :
    complexAction A (z •w)=z •complexAction A w := by
  ext i
  fin_cases i <;> simp [complexAction,complexMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Pi.smul_apply,smul_eq_mul] <;> ring

theorem complex_eigenvector_of_quadratic_root (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ)
    (hchar : z^2-Matrix.trace A*z+A.det=0) :
    ∃ w : Fin 2 → ℂ,w≠0 ∧ A *ᵥw=z •w := by
  simp only [Matrix.trace_fin_two,Matrix.det_fin_two] at hchar
  by_cases hb : A 0 1=0
  · simp only [hb,zero_mul,sub_zero] at hchar
    by_cases hd : z=A 1 1
    · refine ⟨![0,1],?_,?_⟩
      · intro hz
        have h := congrArg (fun w : Fin 2 → ℂ => w 1) hz
        simpa using h
      · ext i
        fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,hb,hd]
    · have hf : (z-A 0 0)*(z-A 1 1)=0 := by linear_combination hchar
      have ha : z=A 0 0 := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr hd))
      refine ⟨![A 0 0-A 1 1,A 1 0],?_,?_⟩
      · intro hz
        have h := congrArg (fun w : Fin 2 → ℂ => w 0) hz
        have hzero : A 0 0-A 1 1=0 := by simpa using h
        exact hd (ha.trans (sub_eq_zero.mp hzero))
      · ext i
        fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,hb,ha] <;> ring
  · refine ⟨![A 0 1,z-A 0 0],?_,?_⟩
    · intro hz
      have h := congrArg (fun w : Fin 2 → ℂ => w 0) hz
      exact hb (by simpa using h)
    · ext i
      fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul]
      · ring
      · linear_combination -hchar

theorem unit_eigenstate_of_halfTrace_le (A : Transfer.Mat2) (hdet : A.det=1)
    (htrace : |Matrix.trace A/2|≤1) :
    ∃ (z : ℂ) (w : Fin 2 → ℂ),‖z‖=1 ∧ w≠0 ∧ complexAction A w=z •w := by
  have hband : Matrix.trace A∈Icc (-2:ℝ) 2 := by
    have h := abs_le.mp htrace
    constructor <;> linarith
  obtain ⟨hroot,hnorm,_⟩ := Discrete.phaseRoot_properties (Matrix.trace A) hband
  have hdet' : A 0 0*A 1 1-A 0 1*A 1 0=1 := by
    simpa only [Matrix.det_fin_two] using hdet
  have hc : (Discrete.phaseRoot (Matrix.trace A))^2-
      Matrix.trace (complexMatrix A)*Discrete.phaseRoot (Matrix.trace A)+(complexMatrix A).det=0 := by
    simpa only [complexMatrix,Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.map_apply,
      ← Complex.ofReal_add,← Complex.ofReal_mul,← Complex.ofReal_sub,hdet',Complex.ofReal_one]
      using hroot
  obtain ⟨w,hw,heq⟩ := complex_eigenvector_of_quadratic_root (complexMatrix A) _ hc
  exact ⟨_,w,hnorm,hw,heq⟩

end ACInstability.Floquet
