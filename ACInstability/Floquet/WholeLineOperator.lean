/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module
public import ACInstability.Floquet.WholeLineSelfAdjoint

/-! The actual bounded-measurable whole-line Schrödinger operator on L²(ℝ).
Its domain is exactly weak H²(ℝ), without any boundary trace condition.
The real potential multiplier and bounded perturbation of D†D are proved
self-adjoint. The multiplier proof reuses the checked half-line construction
with the actual full Lebesgue measure. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace LinearPMap
namespace ACInstability.Floquet.WholeLine
open ACInstability.Continuum
structure BoundedRealPotential where
  toFun : ℝ → ℝ
  measurable : Measurable toFun
  bound : ℝ≥0
  abs_le : ∀ x, |toFun x| ≤ bound

namespace BoundedRealPotential

instance : CoeFun BoundedRealPotential (fun _ => ℝ → ℝ) := ⟨toFun⟩

theorem ae_abs_le (V : BoundedRealPotential) :
    ∀ᵐ x ∂(volume:Measure ℝ),|V x|≤(V.bound:ℝ) :=
  Eventually.of_forall V.abs_le
/-- Multiplication by a bounded potential preserves square integrability. -/
theorem mul_memLp (V : BoundedRealPotential) (u : WholeLineL2) :
    MemLp (fun x => (V x : ℂ) * u x) 2 volume := by
  apply MemLp.of_le_mul (Lp.memLp u)
  · exact ((Complex.continuous_ofReal.measurable.comp V.measurable).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u)
  · filter_upwards [V.ae_abs_le] with x hx
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right hx (norm_nonneg (u x))

/-- The actual quotient-valued pointwise multiplication map. -/
def mulL2 (V : BoundedRealPotential) (u : WholeLineL2) : WholeLineL2 :=
  (V.mul_memLp u).toLp (fun x => (V x : ℂ) * u x)

theorem coeFn_mulL2 (V : BoundedRealPotential) (u : WholeLineL2) :
    V.mulL2 u =ᵐ[volume] fun x => (V x : ℂ) * u x :=
  (V.mul_memLp u).coeFn_toLp

/-- Multiplication by the potential, as a complex-linear map on the true `L²` space. -/
def mulLinear (V : BoundedRealPotential) : WholeLineL2 →ₗ[ℂ] WholeLineL2 where
  toFun := V.mulL2
  map_add' u v := by
    apply Lp.ext
    filter_upwards [V.coeFn_mulL2 (u+v), V.coeFn_mulL2 u,
      V.coeFn_mulL2 v, Lp.coeFn_add u v, Lp.coeFn_add (V.mulL2 u) (V.mulL2 v)]
      with x hsum hu hv huv hout
    simp only [hsum, hu, hv, huv, hout, Pi.add_apply, mul_add]
  map_smul' c u := by
    change V.mulL2 (c • u) = c • V.mulL2 u
    apply Lp.ext
    filter_upwards [V.coeFn_mulL2 (c • u), V.coeFn_mulL2 u,
      Lp.coeFn_smul c u, Lp.coeFn_smul c (V.mulL2 u)] with x hcu hu hcin hcout
    simp only [hcu, hu, hcin, hcout, Pi.smul_apply, smul_eq_mul]
    ring

theorem norm_mulL2_le (V : BoundedRealPotential) (u : WholeLineL2) :
    ‖V.mulL2 u‖ ≤ (V.bound : ℝ) * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [V.coeFn_mulL2 u, V.ae_abs_le] with x hxu hx
  rw [hxu, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The bounded potential operator on `L²(ℝ)`, with its actual pointwise action. -/
def operator (V : BoundedRealPotential) : WholeLineL2 →L[ℂ] WholeLineL2 :=
  V.mulLinear.mkContinuous V.bound V.norm_mulL2_le

theorem coeFn_operator (V : BoundedRealPotential) (u : WholeLineL2) :
    V.operator u =ᵐ[volume] fun x => (V x : ℂ) * u x :=
  V.coeFn_mulL2 u

theorem norm_operator_le (V : BoundedRealPotential) : ‖V.operator‖ ≤ (V.bound : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound V.operator V.bound.coe_nonneg
  exact V.norm_mulL2_le

/-- A real bounded potential is self-adjoint as a multiplication operator. -/
theorem operator_isSelfAdjoint (V : BoundedRealPotential) : IsSelfAdjoint V.operator := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change ⟪V.operator u, v⟫_ℂ = ⟪u, V.operator v⟫_ℂ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [V.coeFn_operator u, V.coeFn_operator v] with x hu hv
  rw [hu, hv]
  simp [RCLike.inner_apply, mul_assoc, mul_comm]


end BoundedRealPotential

def schrodinger (V : BoundedRealPotential) : WholeLineL2→ₗ.[ℂ]WholeLineL2 :=
  laplacian+(V.operator:WholeLineL2→ₗ[ℂ]WholeLineL2).toPMap ⊤

theorem schrodinger_selfAdjoint (V : BoundedRealPotential) : IsSelfAdjoint (schrodinger V) :=
  isSelfAdjoint_add_of_isSelfAdjoint laplacian_selfAdjoint_positive.1 V.operator_isSelfAdjoint

theorem schrodinger_domain (V : BoundedRealPotential) : (schrodinger V).domain=sobolevH2 := by
  ext u
  change u∈laplacian.domain ⊓ ⊤ ↔ u∈sobolevH2
  rw [inf_top_eq,mem_laplacian_domain_iff]

theorem laplacian_action (u : laplacian.domain) :
    ∃ g h : WholeLineL2,HasWeakDerivative u g ∧ HasWeakDerivative g h ∧ laplacian u= -h := by
  obtain ⟨hD,hg⟩ := (mem_domain_pmapMul_iff
    (minimalDerivative†) minimalDerivative (u:WholeLineL2)).mp u.2
  let g : WholeLineL2 := minimalDerivative ⟨u,hD⟩
  have hgM : g∈maximalDerivative.domain := hg
  let h : WholeLineL2 := maximalDerivative ⟨g,hgM⟩
  have hUM : (u:WholeLineL2)∈maximalDerivative.domain := minimalDerivative_le_maximal.1 hD
  have he : maximalDerivative ⟨u,hUM⟩=g :=
    (minimalDerivative_le_maximal.2 (x:=⟨u,hD⟩) (y:=⟨u,hUM⟩) rfl).symm
  refine ⟨g,h,he ▸ maximalDerivative_hasWeakDerivative ⟨u,hUM⟩,
    maximalDerivative_hasWeakDerivative ⟨g,hgM⟩,?_⟩
  change laplacian u= -(-(minimalDerivative† ⟨g,hg⟩))
  rw [neg_neg]
  exact pmapMul_apply (minimalDerivative†) minimalDerivative u hg

theorem schrodinger_action (V : BoundedRealPotential) (u : (schrodinger V).domain) :
    ∃ g h : WholeLineL2,HasWeakDerivative u g ∧ HasWeakDerivative g h ∧
      schrodinger V u= -h+V.operator u := by
  have hu : (u:WholeLineL2)∈laplacian.domain := u.2.1
  obtain ⟨g,h,hug,hgh,ha⟩ := laplacian_action ⟨u,hu⟩
  exact ⟨g,h,hug,hgh,congrArg (fun y : WholeLineL2 => y+V.operator u) ha⟩

theorem schrodinger_mem_domain_of_weak (V : BoundedRealPotential) (u g h : WholeLineL2)
    (hug : HasWeakDerivative u g) (hgh : HasWeakDerivative g h) : u∈(schrodinger V).domain := by
  rw [schrodinger_domain]
  exact (mem_sobolevH2_iff u).mpr ⟨g,h,hug,hgh⟩

theorem schrodinger_action_of_weak (V : BoundedRealPotential) (u g h : WholeLineL2)
    (hug : HasWeakDerivative u g) (hgh : HasWeakDerivative g h)
    (hu : u∈(schrodinger V).domain) :
    schrodinger V ⟨u,hu⟩= -h+V.operator u := by
  obtain ⟨g',h',hug',hgh',ha⟩ := schrodinger_action V ⟨u,hu⟩
  have hg : g'=g := HasWeakDerivative.unique hug' hug
  rw [hg] at hgh'
  have hh : h'=h := HasWeakDerivative.unique hgh' hgh
  rwa [hh] at ha

def schrodingerGraph (V : BoundedRealPotential) (u f : WholeLineL2) : Prop :=
  ∃ g h : WholeLineL2,HasWeakDerivative u g ∧ HasWeakDerivative g h ∧ f= -h+V.operator u

theorem schrodingerGraph_iff (V : BoundedRealPotential) (u f : WholeLineL2) :
    schrodingerGraph V u f ↔ ∃ hu : u∈(schrodinger V).domain,schrodinger V ⟨u,hu⟩=f := by
  constructor
  · rintro ⟨g,h,hug,hgh,rfl⟩
    exact ⟨schrodinger_mem_domain_of_weak V u g h hug hgh,
      schrodinger_action_of_weak V u g h hug hgh _⟩
  · rintro ⟨hu,rfl⟩
    obtain ⟨g,h,hug,hgh,ha⟩ := schrodinger_action V ⟨u,hu⟩
    exact ⟨g,h,hug,hgh,ha⟩
end ACInstability.Floquet.WholeLine
