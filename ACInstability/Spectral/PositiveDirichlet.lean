module
public import ACInstability.Spectral.PositiveSupport

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Continuum

theorem dirichletSchrodinger_inner_re_nonneg (V : BoundedRealPotential)
    (hV : ∀ x, 0<x → 0≤V x) (u : (dirichletSchrodinger V).domain) :
    0≤(inner ℂ (u:HalfLineL2) (dirichletSchrodinger V u)).re := by
  let u0 : sobolevH10 := ⟨u,((mem_dirichletSchrodinger_domain_iff V u).mp u.2).1⟩
  have hi := inner_dirichletSchrodinger V u0 u
  rw [hi,Complex.add_re]
  apply add_nonneg _ (V.inner_operator_re_nonneg hV u)
  change 0≤RCLike.re (inner ℂ (dirichletDerivative u0) (dirichletDerivative u0))
  rw [← norm_sq_eq_re_inner]
  positivity

theorem dirichlet_realPVM_negative_zero (V : BoundedRealPotential)
    (hV : ∀ x, 0<x → 0≤V x)
    (C : CayleyRealization (schrodinger .dirichlet V)) (f : HalfLineL2) :
    C.realPVM.diag f (Iio (0:ℝ))=0 := by
  exact C.negative_halfline_measure_zero (dirichletSchrodinger_inner_re_nonneg V hV) f
end ACInstability.Continuum
