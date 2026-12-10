module
public import ACInstability.Essential.WeakCompact

/-! Uniformly bounded vectors are weakly null once their inner products
vanish against a dense core. The dense core is a proved hypothesis, with
no appeal to an unspecified spectral expansion or weak compactness. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped InnerProductSpace
namespace ACInstability.Essential
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem tendsto_inner_zero_of_dense_core (S : Set H) (hS : Dense S)
    (u : ℕ → H) (C : ℝ) (hC : 0≤C) (hbound : ∀ n,‖u n‖≤C)
    (hcore : ∀ g∈S,Tendsto (fun n => inner ℂ g (u n)) atTop (nhds 0)) :
    ∀ g : H,Tendsto (fun n => inner ℂ g (u n)) atTop (nhds 0) := by
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*(C+1))
  have hδ : 0<δ := div_pos hε (by positivity)
  obtain ⟨v,hv,hgv⟩ := hS.exists_dist_lt g hδ
  have hdist : ‖g-v‖<δ := by simpa only [dist_eq_norm] using hgv
  have hprod : ‖g-v‖*C<ε/2 := by
    have hm := mul_le_mul_of_nonneg_right hdist.le hC
    have heq : δ*(2*(C+1))=ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hev := Metric.tendsto_nhds.mp (hcore v hv) (ε/2) (by positivity)
  filter_upwards [hev] with n hn
  have hn' : ‖inner ℂ v (u n)‖<ε/2 := by simpa only [dist_zero_right] using hn
  rw [dist_zero_right]
  calc
    ‖inner ℂ g (u n)‖=‖inner ℂ (g-v) (u n)+inner ℂ v (u n)‖ := by
      congr 1
      rw [inner_sub_left]
      abel
    _ ≤ ‖inner ℂ (g-v) (u n)‖+‖inner ℂ v (u n)‖ := norm_add_le _ _
    _ ≤ ‖g-v‖*C+‖inner ℂ v (u n)‖ := by
      have hi := norm_inner_le_norm (𝕜 := ℂ) (g-v) (u n)
      have hm := mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg (g-v))
      linarith
    _ < ε := by linarith

end ACInstability.Essential
