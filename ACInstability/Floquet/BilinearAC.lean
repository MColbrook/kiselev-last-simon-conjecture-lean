module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Bounded real-bilinear maps preserve local absolute continuity. This
extends the pinned Mathlib scalar-product proof to explicit CLM instances.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
namespace ACInstability.Floquet

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem bilinear_absolutelyContinuousOnInterval (A : E →L[ℝ] F →L[ℝ] G)
    (f : ℝ → E) (g : ℝ → F) (a b : ℝ)
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x => A (f x) (g x)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  have hAnorm (u : E) (v : F) : ‖A u v‖ ≤ ‖A‖ * ‖u‖ * ‖v‖ :=
    ((A u).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (A.le_opNorm u) (norm_nonneg v))
  have hdist (u u' : E) (v v' : F) :
      dist (A u v) (A u' v') ≤ ‖A‖ * ‖u‖ * dist v v' + ‖A‖ * dist u u' * ‖v'‖ := by
    calc
      _ ≤ dist (A u v) (A u v') + dist (A u v') (A u' v') := dist_triangle _ _ _
      _ ≤ ‖A‖ * ‖u‖ * dist v v' + ‖A‖ * dist u u' * ‖v'‖ := by
        apply add_le_add
        · simpa only [dist_eq_norm, map_sub] using hAnorm u (v - v')
        · have hh := hAnorm (u - u') v'
          simpa only [dist_eq_norm, map_sub, ContinuousLinearMap.sub_apply] using hh
  unfold AbsolutelyContinuousOnInterval at hf hg
  apply squeeze_zero' ?_ ?_ (by
    simpa using (hg.const_mul (‖A‖ * C)).add (hf.const_mul (‖A‖ * D)))
  · exact Eventually.of_forall (fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg))
  rw [eventually_inf_principal]
  filter_upwards with (n, I) hI
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hli := (hI.left i hi).left
  have hri := (hI.left i hi).right
  calc
    _ ≤ ‖A‖ * ‖f (I i).1‖ * dist (g (I i).1) (g (I i).2) +
        ‖A‖ * dist (f (I i).1) (f (I i).2) * ‖g (I i).2‖ := hdist _ _ _ _
    _ ≤ (‖A‖ * C) * dist (g (I i).1) (g (I i).2) +
        (‖A‖ * D) * dist (f (I i).1) (f (I i).2) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hC _ hli) (norm_nonneg A)) (dist_nonneg)
      · have hh := mul_le_mul_of_nonneg_left (hD _ hri)
          (mul_nonneg (norm_nonneg A) (dist_nonneg : 0 ≤ dist (f (I i).1) (f (I i).2)))
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hh
end ACInstability.Floquet
