/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Continuum.WeakODE
public import ACInstability.Continuum.ClosedAdjoint
public import ACInstability.Continuum.ClosedProduct

/-! Actual whole-line L² weak derivatives. The test-operator construction and
weak-domain equivalence adapt the checked half-line project proofs to all of
ℝ. Mathlib supplies true compact smooth tests, L² quotients, distributional
separation and graph-adjoint constructions; no weak derivative is assumed. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace LinearPMap Distributions ContDiff
namespace ACInstability.Floquet.WholeLine
open ACInstability.Continuum
abbrev WholeLineL2 := Lp ℂ 2 (volume : Measure ℝ)


/-- The open whole spatial line, used as the support domain of test functions. -/
def wholeLineOpen : Opens ℝ := ⊤

/-- Smooth complex test functions compactly supported on the whole line. -/
abbrev WholeLineTest := TestFunction wholeLineOpen ℂ ⊤

theorem test_memLp (f : WholeLineTest) : MemLp (fun x => f x) 2 volume :=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

/-- The canonical complex-linear injection of test functions into the actual whole-line `L²`. -/
def testToL2 : WholeLineTest →ₗ[ℂ] WholeLineL2 where
  toFun f := (test_memLp f).toLp f
  map_add' f g := by
    change (test_memLp (f+g)).toLp (fun x => (f+g) x) =
      (test_memLp f).toLp f + (test_memLp g).toLp g
    apply Lp.ext
    filter_upwards [(test_memLp (f+g)).coeFn_toLp,
      (test_memLp f).coeFn_toLp, (test_memLp g).coeFn_toLp,
      Lp.coeFn_add ((test_memLp f).toLp f) ((test_memLp g).toLp g)] with x hfg hf hg hsum
    rw [hfg, hsum]
    change f x + g x = _
    rw [Pi.add_apply, hf, hg]
  map_smul' c f := by
    change (test_memLp (c • f)).toLp (c • f) = c • (test_memLp f).toLp f
    apply Lp.ext
    filter_upwards [(test_memLp (c • f)).coeFn_toLp,
      (test_memLp f).coeFn_toLp,
      Lp.coeFn_smul c ((test_memLp f).toLp f)] with x hcf hf hsum
    rw [hcf, hsum]
    change c • f x = _
    rw [Pi.smul_apply, hf]

theorem coeFn_testToL2 (f : WholeLineTest) : testToL2 f =ᵐ[volume] f :=
  (test_memLp f).coeFn_toLp

/-- Test functions have no quotient ambiguity: equality almost everywhere on
the whole real line, together with zero support outside it, implies equality. -/
theorem testToL2_injective : Function.Injective testToL2 := by
  intro f g h
  have hfg : (f : ℝ → ℂ) =ᵐ[volume] g := by
    filter_upwards [coeFn_testToL2 f,coeFn_testToL2 g] with x hf hg
    rw [← hf,← hg,h]
  have he : (f : ℝ → ℂ) =ᵐ[volume.restrict (univ : Set ℝ)] g := by simpa using hfg
  have hpoint := Measure.eqOn_open_of_ae_eq he isOpen_univ
    f.continuous.continuousOn g.continuous.continuousOn
  apply TestFunction.ext
  intro x
  exact hpoint (mem_univ x)
/-- Ordinary differentiation on whole-line test functions, bundled as a continuous linear map. -/
def testDerivative : WholeLineTest →L[ℂ] WholeLineTest := TestFunction.lineDerivCLM ℂ (1 : ℝ)

theorem testDerivative_apply (f : WholeLineTest) (x : ℝ) :
    testDerivative f x = deriv f x := by
  rw [testDerivative, TestFunction.lineDerivCLM_apply_of_le (by simp)]
  rw [(f.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
    fderiv_apply_one_eq_deriv]

/-- The derivative on the dense test-function image, as a genuine partial linear map. -/
def testDerivativePMap : WholeLineL2 →ₗ.[ℂ] WholeLineL2 where
  domain := LinearMap.range testToL2
  toFun := testToL2.comp (testDerivative.toLinearMap.comp
    (LinearEquiv.ofInjective testToL2 testToL2_injective).symm.toLinearMap)

theorem testToL2_mem_testDerivative_domain (f : WholeLineTest) :
    testToL2 f ∈ testDerivativePMap.domain :=
  LinearMap.mem_range_self testToL2 f

/-- On each actual test function the partial map acts by its ordinary derivative. -/
theorem testDerivativePMap_apply (f : WholeLineTest) :
    testDerivativePMap ⟨testToL2 f, testToL2_mem_testDerivative_domain f⟩ =
      testToL2 (testDerivative f) := by
  change testToL2 (testDerivative
    ((LinearEquiv.ofInjective testToL2 testToL2_injective).symm
      ((LinearEquiv.ofInjective testToL2 testToL2_injective) f))) = _
  rw [LinearEquiv.symm_apply_apply]


theorem testToL2_dense : Dense (LinearMap.range testToL2 : Set WholeLineL2) := by
  apply dense_iff_orthogonal_eq_bot.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  have hloc : LocallyIntegrableOn (fun x => u x) (univ : Set ℝ) volume :=
    ((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have hz : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ (univ : Set ℝ) → u x=0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_univ hloc
    intro g hg hgcomp hgsupp
    let gr : TestFunction wholeLineOpen ℝ ⊤ := ⟨g,hg,hgcomp,hgsupp⟩
    let gc : WholeLineTest := TestFunction.postcompCLM Complex.ofRealCLM gr
    have hig : ⟪testToL2 gc,u⟫_ℂ=0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ _).mp hu
        (testToL2 gc) (LinearMap.mem_range_self testToL2 gc))
    rw [← hig,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coeFn_testToL2 gc] with x hgc
    rw [hgc]
    change g x • u x=⟪(g x:ℂ),u x⟫_ℂ
    simp only [RCLike.inner_apply,Complex.conj_ofReal,
      RCLike.real_smul_eq_coe_mul,RCLike.ofReal_eq_complex_ofReal,mul_comm]
  apply Lp.ext
  filter_upwards [hz,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hzero
  exact (hx (mem_univ x)).trans hzero.symm

theorem testDerivativePMap_dense : HasDenseDomain testDerivativePMap := testToL2_dense
private def complexInnerBilin : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap

private theorem complexInnerBilin_apply (z w : ℂ) :
    complexInnerBilin z w = ⟪z, w⟫_ℂ := by
  simp [complexInnerBilin, RCLike.inner_apply, mul_comm]

/-- The `L²` test-function inner product equals its usual integral on the real
line, because both functions vanish outside the whole real line. -/
theorem inner_testToL2_eq_integral (f g : WholeLineTest) :
    ⟪testToL2 f,testToL2 g⟫_ℂ=∫ x : ℝ,⟪f x,g x⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_testToL2 f,coeFn_testToL2 g] with x hf hg
  rw [hf,hg]
/-- Integration by parts with the ordinary test-function derivative. -/
theorem inner_testDerivative_eq_neg (f g : WholeLineTest) :
    ⟪testToL2 (testDerivative f), testToL2 g⟫_ℂ =
      - ⟪testToL2 f, testToL2 (testDerivative g)⟫_ℂ := by
  have hfg : Integrable (fun x => complexInnerBilin (f x) ((testDerivative g) x)) :=
    f.integrable_bilin complexInnerBilin
      ((testDerivative g).continuous.continuousOn.locallyIntegrableOn MeasurableSet.univ)
  have hdfg : Integrable (fun x => complexInnerBilin ((testDerivative f) x) (g x)) :=
    (testDerivative f).integrable_bilin complexInnerBilin
      (g.continuous.continuousOn.locallyIntegrableOn MeasurableSet.univ)
  have hfg0 : Integrable (fun x => complexInnerBilin (f x) (g x)) :=
    f.integrable_bilin complexInnerBilin
      (g.continuous.continuousOn.locallyIntegrableOn MeasurableSet.univ)
  have hparts := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := complexInnerBilin) (u := (f : ℝ → ℂ)) (v := (g : ℝ → ℂ))
    (u' := fun x => testDerivative f x) (v' := fun x => testDerivative g x)
    (fun x _ => by
      rw [testDerivative_apply]
      exact (f.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
    (fun x _ => by
      rw [testDerivative_apply]
      exact (g.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
    hfg hdfg hfg0
  rw [inner_testToL2_eq_integral, inner_testToL2_eq_integral]
  simp only [complexInnerBilin_apply] at hparts
  exact (neg_eq_iff_eq_neg).mp hparts.symm

/-- Skew symmetry on the genuine dense test domain. -/
theorem testDerivativePMap_formalAdjoint :
    testDerivativePMap.IsFormalAdjoint (-testDerivativePMap) := by
  intro u v
  obtain ⟨f, hf⟩ := u.2
  obtain ⟨g, hg⟩ := v.2
  have hu : u = ⟨testToL2 f, testToL2_mem_testDerivative_domain f⟩ := Subtype.ext hf.symm
  have hv : v = ⟨testToL2 g, testToL2_mem_testDerivative_domain g⟩ := Subtype.ext hg.symm
  subst hu hv
  rw [LinearPMap.neg_apply, inner_neg_right, testDerivativePMap_apply,
    testDerivativePMap_apply]
  exact inner_testDerivative_eq_neg f g


theorem testDerivativePMap_le_negative_adjoint :
    testDerivativePMap ≤ -(testDerivativePMap†) := by
  have hle := testDerivativePMap_formalAdjoint.le_adjoint testDerivativePMap_dense
  refine ⟨hle.1, fun x y hxy => ?_⟩
  have he : -testDerivativePMap x = testDerivativePMap† y := hle.2 hxy
  exact (neg_eq_iff_eq_neg).mp he

/-- The actual ordinary derivative on the test domain is closable. -/
theorem testDerivativePMap_closable : testDerivativePMap.IsClosable :=
  (isClosed_neg (LinearPMap.adjoint_isClosed testDerivativePMap_dense)).isClosable.leIsClosable
    testDerivativePMap_le_negative_adjoint

/-- The minimal derivative: the graph closure of ordinary differentiation on
smooth functions compactly supported on the whole real line. -/
def minimalDerivative : WholeLineL2 →ₗ.[ℂ] WholeLineL2 := testDerivativePMap.closure

theorem minimalDerivative_isClosed : minimalDerivative.IsClosed :=
  testDerivativePMap_closable.closure_isClosed

theorem minimalDerivative_dense : HasDenseDomain minimalDerivative :=
  hasDenseDomain_closure testDerivativePMap_dense testDerivativePMap_closable

/-- The maximal distributional derivative, the negative adjoint of the
minimal derivative. Its weak-derivative meaning is made explicit below. -/
def maximalDerivative : WholeLineL2 →ₗ.[ℂ] WholeLineL2 := -(minimalDerivative†)

theorem minimalDerivative_adjoint_eq : minimalDerivative† = testDerivativePMap† :=
  adjoint_closure_eq_adjoint testDerivativePMap_dense testDerivativePMap_closable

theorem maximalDerivative_eq : maximalDerivative = -(testDerivativePMap†) := by
  rw [maximalDerivative, minimalDerivative_adjoint_eq]

theorem maximalDerivative_isClosed : maximalDerivative.IsClosed :=
  isClosed_neg (LinearPMap.adjoint_isClosed minimalDerivative_dense)

/-- The minimal graph derivative is a restriction of the maximal weak derivative. -/
theorem minimalDerivative_le_maximal : minimalDerivative ≤ maximalDerivative := by
  rw [maximalDerivative_eq]
  exact closure_le_of_isClosed testDerivativePMap_closable
    testDerivativePMap_le_negative_adjoint
    (isClosed_neg (LinearPMap.adjoint_isClosed testDerivativePMap_dense))


/-- The actual weak H¹ domain on the whole line. -/
def sobolevH1 : Submodule ℂ WholeLineL2 := maximalDerivative.domain
/-- The actual weak H² domain on the whole line. -/
def sobolevH2 : Submodule ℂ WholeLineL2 :=
  (pmapMul maximalDerivative maximalDerivative).domain
def HasWeakDerivative (u g : WholeLineL2) : Prop :=
  ∀ φ : WholeLineTest,
    ⟪u, testToL2 (testDerivative φ)⟫_ℂ = -⟪g, testToL2 φ⟫_ℂ

/-- The maximal derivative is genuinely the distributional derivative, not
an unrelated partial map: it has exactly the weak pairing on all test functions. -/
theorem maximalDerivative_hasWeakDerivative (u : maximalDerivative.domain) :
    HasWeakDerivative u (maximalDerivative u) := by
  intro φ
  have hu : (u : WholeLineL2) ∈ testDerivativePMap†.domain := by
    have h : (u : WholeLineL2) ∈ minimalDerivative†.domain := u.2
    rwa [minimalDerivative_adjoint_eq] at h
  have h := (LinearPMap.adjoint_isFormalAdjoint testDerivativePMap_dense
    ⟨u,hu⟩ ⟨testToL2 φ,testToL2_mem_testDerivative_domain φ⟩).symm
  rw [testDerivativePMap_apply] at h
  have he : maximalDerivative u = -testDerivativePMap† ⟨u,hu⟩ :=
    (LinearPMap.ext_iff.mp maximalDerivative_eq).2 (x := u) (hf := u.2) (hg := hu)
  rw [he]
  simpa only [inner_neg_left, neg_neg] using h


theorem hasWeakDerivative_iff (u g : WholeLineL2) :
    HasWeakDerivative u g ↔ ∃ hu : u ∈ maximalDerivative.domain,
      maximalDerivative ⟨u,hu⟩ = g := by
  constructor
  · intro hweak
    have hpair : ∀ χ : testDerivativePMap.domain,
        ⟪u,testDerivativePMap χ⟫_ℂ = ⟪-g,(χ : WholeLineL2)⟫_ℂ := by
      intro χ
      obtain ⟨φ,hφ⟩ := χ.2
      have he : χ = ⟨testToL2 φ,testToL2_mem_testDerivative_domain φ⟩ :=
        Subtype.ext hφ.symm
      rw [he, testDerivativePMap_apply, inner_neg_left]
      exact hweak φ
    have huT : u ∈ testDerivativePMap†.domain :=
      (mem_adjoint_domain_iff_exists testDerivativePMap_dense u).mpr ⟨-g,hpair⟩
    have heT : testDerivativePMap† ⟨u,huT⟩ = -g :=
      adjoint_apply_eq_of_forall_inner testDerivativePMap_dense huT hpair
    have hu : u ∈ maximalDerivative.domain := by
      change u ∈ minimalDerivative†.domain
      rw [minimalDerivative_adjoint_eq]
      exact huT
    refine ⟨hu, ?_⟩
    have he : maximalDerivative ⟨u,hu⟩ = -testDerivativePMap† ⟨u,huT⟩ :=
      (LinearPMap.ext_iff.mp maximalDerivative_eq).2 (x := u) (hf := hu) (hg := huT)
    rw [he,heT,neg_neg]
  · rintro ⟨hu,rfl⟩
    exact maximalDerivative_hasWeakDerivative ⟨u,hu⟩

/-- Weak `L²` derivatives are unique as actual almost-everywhere classes. -/
theorem HasWeakDerivative.unique {u g h : WholeLineL2}
    (hg : HasWeakDerivative u g) (hh : HasWeakDerivative u h) : g = h := by
  obtain ⟨hu,he⟩ := (hasWeakDerivative_iff u g).mp hg
  obtain ⟨hu',he'⟩ := (hasWeakDerivative_iff u h).mp hh
  exact he.symm.trans he'

theorem HasWeakDerivative.add {u v g h : WholeLineL2}
    (hu : HasWeakDerivative u g) (hv : HasWeakDerivative v h) :
    HasWeakDerivative (u+v) (g+h) := by
  intro φ
  rw [inner_add_left, inner_add_left, hu φ, hv φ, neg_add]

theorem HasWeakDerivative.smul {u g : WholeLineL2}
    (hu : HasWeakDerivative u g) (a : ℂ) : HasWeakDerivative (a • u) (a • g) := by
  intro φ
  rw [inner_smul_left, inner_smul_left, hu φ, mul_neg]

theorem HasWeakDerivative.sub {u v g h : WholeLineL2}
    (hu : HasWeakDerivative u g) (hv : HasWeakDerivative v h) :
    HasWeakDerivative (u-v) (g-h) := by
  intro φ
  rw [inner_sub_left, inner_sub_left, hu φ, hv φ]
  ring

/-- The first Sobolev space has precisely its ordinary weak-derivative meaning. -/
theorem mem_sobolevH1_iff (u : WholeLineL2) :
    u ∈ sobolevH1 ↔ ∃ g : WholeLineL2, HasWeakDerivative u g := by
  constructor
  · intro hu
    exact ⟨maximalDerivative ⟨u,hu⟩,maximalDerivative_hasWeakDerivative ⟨u,hu⟩⟩
  · rintro ⟨g,hg⟩
    exact ((hasWeakDerivative_iff u g).mp hg).1

/-- The second Sobolev space is exactly the space of two successive square-integrable
distributional weak derivatives on the whole real line. -/
theorem mem_sobolevH2_iff (u : WholeLineL2) :
    u ∈ sobolevH2 ↔ ∃ g h : WholeLineL2,
      HasWeakDerivative u g ∧ HasWeakDerivative g h := by
  change u ∈ (pmapMul maximalDerivative maximalDerivative).domain ↔ _
  rw [mem_domain_pmapMul_iff]
  constructor
  · rintro ⟨hu,hg⟩
    exact ⟨maximalDerivative ⟨u,hu⟩,
      maximalDerivative ⟨maximalDerivative ⟨u,hu⟩,hg⟩,
      maximalDerivative_hasWeakDerivative ⟨u,hu⟩,
      maximalDerivative_hasWeakDerivative ⟨maximalDerivative ⟨u,hu⟩,hg⟩⟩
  · rintro ⟨g,h,hug,hgh⟩
    obtain ⟨hu,he⟩ := (hasWeakDerivative_iff u g).mp hug
    obtain ⟨hg,-⟩ := (hasWeakDerivative_iff g h).mp hgh
    exact ⟨hu,he.symm ▸ hg⟩
end ACInstability.Floquet.WholeLine
