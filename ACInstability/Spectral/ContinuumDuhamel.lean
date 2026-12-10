module

public import ACInstability.Spectral.Duhamel
public import ACInstability.Transfers.ContinuumDeterminant
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.FunProp

/-! Complex-energy stability of the genuine continuum fundamental
matrices. An auxiliary complex row-sum norm is used only for the stability
calculation; the real hypotheses keep the source's Euclidean operator norm.
Uniform cell errors are proved from the actual analytic matrix exponential. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped Matrix Matrix.Norms.Operator
open Set Filter
open ACInstability.Transfer ACInstability.ContinuumTransfer

namespace ACInstability.Spectral

def continuumComplexCell (a : ℝ) (z : ℂ) : ComplexMat2 := constantTransfer (a:ℂ) z 1

def continuumComplexEndpoint (v : ℕ→ℝ) (z : ℂ) (n : ℕ) : ComplexMat2 :=
  endpointTransfer (fun n => (v n:ℂ)) z n

def complexMatrixUnit (i j : Fin 2) : ComplexMat2 := fun a b => if a=i ∧ b=j then 1 else 0

theorem embedRealMatrix_continuous : Continuous (embedRealMatrix : Mat2→ComplexMat2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))

theorem embedRealMatrix_constantTransfer (a E t : ℝ) :
    embedRealMatrix (constantTransfer a E t)=constantTransfer (a:ℂ) (E:ℂ) t := by
  let : NormedAlgebra ℚ Mat2 := .restrictScalars ℚ ℝ Mat2
  let : NormedAlgebra ℚ ComplexMat2 := .restrictScalars ℚ ℂ ComplexMat2
  have hm := NormedSpace.map_exp Complex.ofRealHom.mapMatrix
    embedRealMatrix_continuous (t • generator a E)
  have harg : embedRealMatrix (t • generator a E)=t • generator (a:ℂ) (E:ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [embedRealMatrix,generator,Matrix.smul_apply,smul_eq_mul]
  change embedRealMatrix (NormedSpace.exp (t • generator a E))=
    NormedSpace.exp (t • generator (a:ℂ) (E:ℂ))
  rw [←harg]
  exact hm

theorem continuumComplexEndpoint_real (v : ℕ→ℝ) (E : ℝ) (n : ℕ) :
    continuumComplexEndpoint v (E:ℂ) n=embedRealMatrix (endpointTransfer v E n) := by
  induction n with
  | zero => simp [continuumComplexEndpoint,endpointTransfer,embedRealMatrix_one]
  | succ n ih =>
    rw [continuumComplexEndpoint,endpointTransfer_succ]
    change constantTransfer (v n:ℂ) (E:ℂ) 1*continuumComplexEndpoint v (E:ℂ) n=_
    rw [ih,←embedRealMatrix_constantTransfer,←embedRealMatrix_mul]
    rfl

theorem continuumComplexCell_contDiff (E : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ×ℝ => continuumComplexCell p.1 ((E:ℂ)+(p.2:ℂ)*Complex.I)) := by
  have hreal : ContDiff ℝ 1 (fun p : ℝ×ℝ => (p.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ 1 (fun p : ℝ×ℝ => (p.2:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hc : ContDiff ℝ 1 (fun p : ℝ×ℝ => (p.1:ℂ)-((E:ℂ)+(p.2:ℂ)*Complex.I)) :=
    hreal.sub (contDiff_const.add (him.mul contDiff_const))
  have hexp : ContDiff ℝ 1 (NormedSpace.exp : ComplexMat2→ComplexMat2) :=
    contDiff_iff_contDiffAt.mpr fun A => (NormedSpace.exp_analytic (𝕂 := ℝ) A).contDiffAt
  have hfunc : (fun p : ℝ×ℝ => continuumComplexCell p.1 ((E:ℂ)+(p.2:ℂ)*Complex.I)) =
      fun p => NormedSpace.exp (complexMatrixUnit 0 1+
        ((p.1:ℂ)-((E:ℂ)+(p.2:ℂ)*Complex.I)) • complexMatrixUnit 1 0) := by
    funext p
    simp only [continuumComplexCell,constantTransfer,one_smul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [generator,complexMatrixUnit]
  rw [hfunc]
  exact hexp.comp (contDiff_const.add (hc.smul_const (complexMatrixUnit 1 0)))

/-- Uniform O(epsilon) error for the genuine complex barrier cell, including
all real heights in the prescribed bounded interval. -/
theorem continuumComplexCell_uniform_error (E M : ℝ) :
    ∃ K : ℝ, 0<K ∧ ∀ a∈Icc (-M) M, ∀ ε∈Icc (-1:ℝ) 1,
      ‖continuumComplexCell a ((E:ℂ)+(ε:ℂ)*Complex.I)-continuumComplexCell a (E:ℂ)‖≤K*|ε| := by
  have hdiff := (continuumComplexCell_contDiff E).contDiffOn
    (s := (Icc (-M) M)×ˢ(Icc (-1:ℝ) 1))
  obtain ⟨K,hK⟩ := hdiff.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  intro a ha ε hε
  have h := hK.dist_le_mul (x := (a,ε)) (y := (a,0)) ⟨ha,hε⟩ ⟨ha,by norm_num⟩
  have hdist : dist (a,ε) (a,0)=|ε| := by
    simp [Prod.dist_eq]
  rw [hdist,dist_eq_norm] at h
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at h
  nlinarith [abs_nonneg ε]

def complexMatrixEntryCLM (i j : Fin 2) : ComplexMat2→L[ℝ]ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := by intro A B; rfl
      map_smul' := by intro c A; rfl }

theorem complex_constantTransfer_entry_hasDerivAt (v E : ℂ) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => constantTransfer v E s i j)
      ((generator v E*constantTransfer v E t) i j) t :=
  (complexMatrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (constantTransfer_hasDerivAt v E t)

theorem complex_constantTransfer_det (v E : ℂ) (t : ℝ) :
    (constantTransfer v E t).det=1 := by
  let F := constantTransfer v E
  have hd (s : ℝ) : HasDerivAt (fun t => (F t).det) 0 s := by
    have h := ((complex_constantTransfer_entry_hasDerivAt v E s 0 0).mul
      (complex_constantTransfer_entry_hasDerivAt v E s 1 1)).sub
        ((complex_constantTransfer_entry_hasDerivAt v E s 0 1).mul
          (complex_constantTransfer_entry_hasDerivAt v E s 1 0))
    have hzero : (generator v E*F s) 0 0*F s 1 1+F s 0 0*(generator v E*F s) 1 1-
        ((generator v E*F s) 0 1*F s 1 0+F s 0 1*(generator v E*F s) 1 0)=0 := by
      simp [generator,Matrix.mul_apply,Fin.sum_univ_two]
      ring
    apply (h.congr_deriv hzero).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun t => by
      simp only [Matrix.det_fin_two,Pi.mul_apply,Pi.sub_apply,F]
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa only [F,constantTransfer_zero,Matrix.det_one] using h

theorem continuumComplexEndpoint_det (v : ℕ→ℝ) (z : ℂ) (n : ℕ) :
    (continuumComplexEndpoint v z n).det=1 := by
  induction n with
  | zero => simp [continuumComplexEndpoint,endpointTransfer]
  | succ n ih =>
    change (constantTransfer (v n:ℂ) z 1*continuumComplexEndpoint v z n).det=1
    rw [Matrix.det_mul,complex_constantTransfer_det,ih,one_mul]

end ACInstability.Spectral
