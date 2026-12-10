module
public import ACInstability.Spectral.EndpointCriterion
public import ACInstability.Transfers.OutsideBand
public import Mathlib.Topology.Instances.Rat

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open ACInstability.Transfer
open scoped BoundedContinuousFunction Matrix.Norms.L2Operator
namespace ACInstability.Spectral

theorem discreteACSupport_null_above (v : ℕ →ᵇ ℝ)
    (hv : Tendsto v atTop (nhds 0)) (δ : ℝ) (hδ : 0<δ) :
    volume (Ici (2+2*δ)∩discreteACSupport v)=0 := by
  have he : ∀ᶠ n : ℕ in atTop, |v n|<δ := by
    simpa only [Real.dist_eq,sub_zero] using hv.eventually (Metric.ball_mem_nhds 0 hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  apply discreteACSupport_null_of_eventual_endpoint_growth v (Ici (2+2*δ)) measurableSet_Ici
    (fun _ => 1) (fun n => (1+δ)^n) (fun n s => if s=0 then N else N+n)
  · apply Filter.Eventually.of_forall
    intro n E hE
    change 2+2*δ≤E at hE
    refine ⟨0,by norm_num,?_⟩
    change (1+δ)^n ≤ ‖discreteTransfer v E (N+n)*(discreteTransfer v E N)⁻¹‖
    rw [discreteTransfer_relative]
    apply discreteTransferFrom_growth_above v E δ N hδ
    intro i
    have hi := (abs_lt.mp (hN (N+i) (by omega))).2
    exact le_of_lt (by linarith [hE])
  · have hh := (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1<(1+δ))).atTop_mul_const
      (by norm_num : (0:ℝ)<1/2)
    simpa only [Nat.cast_one,div_eq_mul_inv,one_add_one_eq_two,one_mul] using hh

theorem discreteACSupport_null_below (v : ℕ →ᵇ ℝ)
    (hv : Tendsto v atTop (nhds 0)) (δ : ℝ) (hδ : 0<δ) :
    volume (Iic (-2-2*δ)∩discreteACSupport v)=0 := by
  have he : ∀ᶠ n : ℕ in atTop, |v n|<δ := by
    simpa only [Real.dist_eq,sub_zero] using hv.eventually (Metric.ball_mem_nhds 0 hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  apply discreteACSupport_null_of_eventual_endpoint_growth v (Iic (-2-2*δ)) measurableSet_Iic
    (fun _ => 1) (fun n => (1+δ)^n) (fun n s => if s=0 then N else N+n)
  · apply Filter.Eventually.of_forall
    intro n E hE
    change E≤-2-2*δ at hE
    refine ⟨0,by norm_num,?_⟩
    change (1+δ)^n ≤ ‖discreteTransfer v E (N+n)*(discreteTransfer v E N)⁻¹‖
    rw [discreteTransfer_relative]
    apply discreteTransferFrom_growth_below v E δ N hδ
    intro i
    have hi := (abs_lt.mp (hN (N+i) (by omega))).1
    exact le_of_lt (by linarith [hE])
  · have hh := (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1<(1+δ))).atTop_mul_const
      (by norm_num : (0:ℝ)<1/2)
    simpa only [Nat.cast_one,div_eq_mul_inv,one_add_one_eq_two,one_mul] using hh

theorem ae_discreteACSupport_in_freeBand (v : ℕ →ᵇ ℝ)
    (hv : Tendsto v atTop (nhds 0)) :
    ∀ᵐ E ∂volume, E∈discreteACSupport v → E∈Ioo (-2:ℝ) 2 := by
  let Q : Type := {q : ℚ // 0<(q:ℝ)}
  have hnull : volume (discreteACSupport v \ Icc (-2:ℝ) 2)=0 := by
    apply measure_mono_null (t:=⋃ q : Q,
      (Ici (2+2*(q.val:ℝ))∩discreteACSupport v) ∪
      (Iic (-2-2*(q.val:ℝ))∩discreteACSupport v))
    · intro E hE
      rcases lt_or_gt_of_ne (by
        intro he
        exact hE.2 ⟨by linarith,by linarith⟩ : E ≠ 0) with hneg|hpos
      · have hb : E < -2 := by
          by_contra hn
          apply hE.2
          exact ⟨by linarith,by linarith⟩
        obtain ⟨q,hq0,hq1⟩ := exists_rat_btwn (show (0:ℝ)<(-2-E)/2 by linarith)
        refine mem_iUnion.mpr ⟨⟨q,hq0⟩,Or.inr ⟨?_,hE.1⟩⟩
        change E≤-2-2*(q:ℝ)
        linarith
      · have hb : 2<E := by
          by_contra hn
          exact hE.2 ⟨by linarith,by linarith⟩
        obtain ⟨q,hq0,hq1⟩ := exists_rat_btwn (show (0:ℝ)<(E-2)/2 by linarith)
        refine mem_iUnion.mpr ⟨⟨q,hq0⟩,Or.inl ⟨?_,hE.1⟩⟩
        change 2+2*(q:ℝ)≤E
        linarith
    · apply measure_iUnion_null
      intro q
      exact measure_union_null (discreteACSupport_null_above v hv q.val q.property)
        (discreteACSupport_null_below v hv q.val q.property)
  have ha : ∀ᵐ E ∂volume, E∉discreteACSupport v \ Icc (-2:ℝ) 2 := by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using hnull
  filter_upwards [ha,volume.ae_ne (-2:ℝ),volume.ae_ne (2:ℝ)] with E hE hm hp hmem
  have hclosed : E∈Icc (-2:ℝ) 2 := by
    by_contra hn
    exact hE ⟨hmem,hn⟩
  exact ⟨lt_of_le_of_ne hclosed.1 (Ne.symm hm),lt_of_le_of_ne hclosed.2 hp⟩
end ACInstability.Spectral
