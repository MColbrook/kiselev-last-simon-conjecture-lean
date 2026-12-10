/-
Copyright (c) 2026 Matthew J. Colbrook. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew J. Colbrook
-/
module

public import ACInstability.Continuum.WeakSobolev

/-!
# Actual integral forms of the Dirichlet operators

The form contains the square of the actual weak derivative and the actual
potential-energy integral. Its pairing with the constructed unbounded
operator is proved, so the form comparison concerns the paper's operators.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped InnerProductSpace LinearPMap

namespace ACInstability.Continuum

/-- The norm on the genuine complex `L²` space is the integral square norm. -/
theorem halfLineL2_norm_sq (u : HalfLineL2) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 ∂halfLineMeasure := by
  calc
    _ = RCLike.re ⟪u,u⟫_ℂ := norm_sq_eq_re_inner u
    _ = RCLike.re (∫ x, ⟪u x,u x⟫_ℂ ∂halfLineMeasure) := by rw [L2.inner_def]
    _ = ∫ x, RCLike.re ⟪u x,u x⟫_ℂ ∂halfLineMeasure :=
      (integral_re (L2.integrable_inner u u)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        RCLike.re_eq_complex_re, Complex.ofReal_re]

theorem BoundedRealPotential.energy_eq_integral (V : BoundedRealPotential)
    (u : HalfLineL2) :
    (⟪u,V.operator u⟫_ℂ).re = ∫ x, V x * ‖u x‖^2 ∂halfLineMeasure := by
  rw [V.inner_operator_eq_integral]
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re]

/-- The constructed form is precisely the Dirichlet Schrödinger integral
`∫|u'|² + ∫V|u|²` on the zero-boundary first Sobolev space. -/
theorem dirichletForm_eq_integrals (V : BoundedRealPotential) (u : sobolevH10) :
    dirichletForm V u = (∫ x, ‖(dirichletDerivative u) x‖^2 ∂halfLineMeasure) +
      ∫ x, V x * ‖(u : HalfLineL2) x‖^2 ∂halfLineMeasure := by
  rw [dirichletForm, halfLineL2_norm_sq, V.energy_eq_integral]

/-- The actual unbounded Hamiltonian represents the stated form pairing. -/
theorem inner_dirichletSchrodinger (V : BoundedRealPotential)
    (u : sobolevH10) (v : (dirichletSchrodinger V).domain) :
    ⟪(u : HalfLineL2),dirichletSchrodinger V v⟫_ℂ =
      ⟪dirichletDerivative u,dirichletDerivative
        ⟨v,(mem_dirichletSchrodinger_domain_iff V v).mp v.2 |>.1⟩⟫_ℂ +
        ⟪(u : HalfLineL2),V.operator v⟫_ℂ := by
  change ⟪(u : HalfLineL2),dirichletLaplacian ⟨v,v.2.1⟩ + V.operator v⟫_ℂ = _
  rw [inner_add_right]
  congr 1
  exact (inner_adjointMulSelf dirichletDerivative_dense ⟨v,v.2.1⟩).1 u

/-- The source's exact form inequality for a nonnegative potential, written
as integrals of the actual weak derivative and `L²` representatives. -/
theorem dirichlet_integral_form_dominates_free (V : BoundedRealPotential)
    (hV : ∀ x, 0 < x → 0 ≤ V x) (u : sobolevH10) :
    (∫ x, ‖(dirichletDerivative u) x‖^2 ∂halfLineMeasure) ≤
      dirichletForm V u := by
  rw [← halfLineL2_norm_sq]
  exact dirichletForm_dominates_free V hV u

end ACInstability.Continuum
