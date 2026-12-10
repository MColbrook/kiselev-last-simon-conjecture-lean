module
public import ACInstability.Operators.Discrete
public import ACInstability.Essential.Spectrum
public import ACInstability.Submission.BoundedCertificates
public import Lean.Elab.Tactic.Omega

/-! Actual two-sided Jacobi operators on complex `ℓ²(ℤ)`. Integer translations
are isometries of the actual Hilbert sum; the potential is a genuine bounded
diagonal operator. The real spectrum below is the ordinary bounded two-sided
inverse spectrum of the full-domain operator. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal BoundedContinuousFunction LinearPMap
namespace ACInstability.Floquet

abbrev Lattice := lp (fun _ : ℤ => ℂ) 2

def delta (n : ℤ) : Lattice := lp.single 2 n 1

theorem delta_orthonormal : Orthonormal ℂ delta := by
  rw [orthonormal_iff_ite]
  intro i j
  simp [delta,lp.inner_single_left,lp.single_apply,Pi.single_apply]

def translateIsometry (k : ℤ) : Lattice →ₗᵢ[ℂ] Lattice :=
  ((delta_orthonormal.comp (fun n => n+k)
    (by intro n m h; exact add_right_cancel h)).orthogonalFamily).linearIsometry

def translate (k : ℤ) : Lattice →L[ℂ] Lattice := (translateIsometry k).toContinuousLinearMap

theorem translate_single (k n : ℤ) (z : ℂ) :
    translate k (lp.single 2 n z)=lp.single 2 (n+k) z := by
  change translateIsometry k (lp.single 2 n z)=_
  simp [translateIsometry,LinearIsometry.toSpanSingleton_apply,delta,← lp.single_smul]

theorem translate_coordinate (k : ℤ) (u : Lattice) (n : ℤ) :
    translate k u n=u (n-k) := by
  have h : (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).comp (translate k)=
      lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 (n-k) := by
    apply lp.ext_continuousLinearMap (by norm_num : (2:ℝ≥0∞)≠⊤)
    intro m
    apply ContinuousLinearMap.ext
    intro z
    change translate k (lp.single 2 m z) n=(lp.single (E:=fun _ : ℤ => ℂ) 2 m z) (n-k)
    rw [translate_single]
    by_cases hn : n=m+k
    · subst n
      simp [lp.single_apply,Pi.single_apply]
    · have hnm : n-k≠m := by omega
      simp [lp.single_apply,Pi.single_apply,hn,hnm]
  exact congrArg (fun T : Lattice →L[ℂ] ℂ => T u) h

theorem translate_norm (k : ℤ) (u : Lattice) : ‖translate k u‖=‖u‖ :=
  (translateIsometry k).norm_map u

theorem translate_norm_le (k : ℤ) : ‖translate k‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [translate_norm,one_mul]

theorem translate_add (k l : ℤ) : translate k*translate l=translate (k+l) := by
  ext u n
  change translate k (translate l u) n=translate (k+l) u n
  simp only [translate_coordinate]
  exact congrArg u (by omega : n-k-l=n-(k+l))

theorem translate_zero : translate 0=1 := by
  ext u n
  simp only [translate_coordinate,sub_zero,ContinuousLinearMap.one_apply]

theorem translate_adjoint (k : ℤ) : (translate k).adjoint=translate (-k) := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  have h := (translate k).adjoint_inner_right (delta n) u
  simpa [delta,lp.inner_single_left,translate_single,translate_coordinate] using h

def potentialVector (v : ℤ →ᵇ ℝ) (u : Lattice) : Lattice :=
  ⟨fun n => (v n : ℂ)*u n,by
    apply ((lp.memℓp u).const_smul (‖v‖:ℂ)).mono'
    intro n
    simpa [norm_mul,norm_smul,Complex.norm_real,abs_of_nonneg (norm_nonneg v)] using
      mul_le_mul_of_nonneg_right (v.norm_coe_le_norm n) (norm_nonneg (u n))⟩

def potentialLinear (v : ℤ →ᵇ ℝ) : Lattice →ₗ[ℂ] Lattice where
  toFun := potentialVector v
  map_add' u w := by ext n; exact mul_add _ _ _
  map_smul' z u := by ext n; simp [potentialVector,mul_left_comm]

theorem potentialVector_norm_le (v : ℤ →ᵇ ℝ) (u : Lattice) :
    ‖potentialVector v u‖≤‖v‖*‖u‖ := by
  have h : ‖potentialVector v u‖≤‖(‖v‖:ℂ) •u‖ := by
    apply lp.norm_mono (by norm_num : (2:ℝ≥0∞)≠0)
    intro n
    change ‖(v n:ℂ)*u n‖≤‖(‖v‖:ℂ)*u n‖
    simpa [norm_mul,Complex.norm_real,abs_of_nonneg (norm_nonneg v)] using
      mul_le_mul_of_nonneg_right (v.norm_coe_le_norm n) (norm_nonneg (u n))
  rw [lp.norm_const_smul (by norm_num : (2:ℝ≥0∞)≠0)] at h
  simpa [Complex.norm_real,abs_of_nonneg (norm_nonneg v)] using h

def potentialOperator (v : ℤ →ᵇ ℝ) : Lattice →L[ℂ] Lattice :=
  (potentialLinear v).mkContinuous ‖v‖ (potentialVector_norm_le v)

@[simp] theorem potentialOperator_coordinate (v : ℤ →ᵇ ℝ) (u : Lattice) (n : ℤ) :
    potentialOperator v u n=(v n:ℂ)*u n := rfl

theorem potentialOperator_selfAdjoint (v : ℤ →ᵇ ℝ) : IsSelfAdjoint (potentialOperator v) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u w
  simp only [lp.inner_eq_tsum,potentialOperator_coordinate]
  apply tsum_congr
  intro n
  simp [RCLike.inner_apply,mul_assoc,mul_comm,mul_left_comm]

def wholeJacobi (v : ℤ →ᵇ ℝ) : Lattice →L[ℂ] Lattice :=
  translate 1+translate (-1)+potentialOperator v

theorem wholeJacobi_coordinate (v : ℤ →ᵇ ℝ) (u : Lattice) (n : ℤ) :
    wholeJacobi v u n=u (n-1)+u (n+1)+(v n:ℂ)*u n := by
  simp [wholeJacobi,translate_coordinate]

theorem wholeJacobi_selfAdjoint (v : ℤ →ᵇ ℝ) : IsSelfAdjoint (wholeJacobi v) := by
  change (wholeJacobi v).adjoint=wholeJacobi v
  unfold wholeJacobi
  rw [map_add,map_add,translate_adjoint,translate_adjoint,
    (potentialOperator_selfAdjoint v).adjoint_eq]
  norm_num
  abel

def wholeJacobiPMap (v : ℤ →ᵇ ℝ) : Lattice →ₗ.[ℂ] Lattice :=
  (wholeJacobi v : Lattice →ₗ[ℂ] Lattice).toPMap ⊤

theorem wholeJacobiPMap_selfAdjoint (v : ℤ →ᵇ ℝ) : IsSelfAdjoint (wholeJacobiPMap v) :=
  Submission.bounded_toPMap_selfAdjoint (wholeJacobi v) (wholeJacobi_selfAdjoint v)

def wholeRealSpectrum (v : ℤ →ᵇ ℝ) : Set ℝ :=
  {E | (E:ℂ)∈Continuum.pmapSpectrum (wholeJacobiPMap v)}
end ACInstability.Floquet
