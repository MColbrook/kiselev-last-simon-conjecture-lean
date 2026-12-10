module

public import ACInstability.Floquet.GapCoverage
public import ACInstability.Floquet.DiscreteGapData
public import ACInstability.Floquet.ContinuumGapData

/-! Uniform geometry for the two actual periodic barrier models. All constants
are chosen before the barrier height, period and energy. Historical periodic
spectral theorems are not assumed. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Matrix Matrix.Norms.L2Operator
namespace ACInstability.Floquet
open Transfer Background

def UniformGapGeometry (P : ℝ → ℕ → ℝ → Mat2)
    (phi : ℝ → ℕ → ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ a b : ℝ, a≤b → Icc a b ⊆ D →
    ∃ A B delta : ℝ, A<a ∧ b<B ∧ Icc A B ⊆ D ∧ 0<delta ∧
    ∃ Q : ℕ, 2≤Q ∧ ∃ u v g d e : ℝ,
      0<u ∧ 0<v ∧ 0<g ∧ 0<d ∧ 0<e ∧
      ∀ l∈Ioo (0:ℝ) delta, ∀ q : ℕ, Q≤q →
        (∀ x∈Icc a b, x∈transferGapSet (P l q) →
          ComponentGeometry (P l q) (phi l q) (u*l/(q:ℝ)) (v*l/(q:ℝ)) (g*l) (Icc A B) x) ∧
        (∀ z∈Icc A B, ∀ w∈Icc A B, ∀ m : ℤ,
          phi l q z=(m:ℝ)*Real.pi → phi l q w=((m:ℝ)+1)*Real.pi →
            d/(q:ℝ) ≤ w-z ∧ w-z ≤ e/(q:ℝ))

theorem enlarge_closed_interval (D : Set ℝ) (hD : IsOpen D)
    (a b : ℝ) (hab : a≤b) (hsub : Icc a b⊆D) :
    ∃ A B : ℝ, A<a ∧ b<B ∧ Icc A B⊆D := by
  obtain ⟨r,hr,hrD⟩ := Metric.isOpen_iff.mp hD a (hsub ⟨le_rfl,hab⟩)
  obtain ⟨s,hs,hsD⟩ := Metric.isOpen_iff.mp hD b (hsub ⟨hab,le_rfl⟩)
  refine ⟨a-r/2,b+s/2,by linarith only [hr],by linarith only [hs],?_⟩
  intro x hx
  by_cases hxa : x<a
  · apply hrD
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hxa)]
    linarith only [hx.1,hr]
  · by_cases hxb : x≤b
    · exact hsub ⟨le_of_not_gt hxa,hxb⟩
    · apply hsD
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr (lt_of_not_ge hxb))]
      linarith only [hx.2,hs]

theorem uniform_geometry_of_data (P : ℝ → ℕ → ℝ → Mat2)
    (phi amp : ℝ → ℕ → ℝ → ℝ) (D : Set ℝ) (hD : IsOpen D)
    (hdata : ∀ A B : ℝ, A≤B → Icc A B⊆D →
      ∃ delta : ℝ, 0<delta ∧ ∃ Q : ℕ, 2≤Q ∧ ∃ c C w Bp K : ℝ,
        0<c ∧ 0<C ∧ 0<w ∧ 0<Bp ∧ 0<K ∧
        ∀ l∈Ioo (0:ℝ) delta, ∀ q : ℕ, Q≤q →
          QuantitativeGapData A B (c*(q:ℝ)) (C*(q:ℝ)) (w*l) (K*l) (Bp*l^2)
            (amp l q) (phi l q) (P l q)) : UniformGapGeometry P phi D := by
  intro a b hab hsub
  obtain ⟨A,B,hAa,hbB,hbox⟩ := enlarge_closed_interval D hD a b hab hsub
  have hAB : A≤B := hAa.le.trans (hab.trans hbB.le)
  obtain ⟨delta,hdelta,Q,hQ,c,C,w,Bp,K,hc,hC,hw,hBp,hK,hd⟩ := hdata A B hAB hbox
  let margin := min (a-A) (B-b)
  have hmargin : 0<margin := lt_min (sub_pos.mpr hAa) (sub_pos.mpr hbB)
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.pi/(c*margin))
  refine ⟨A,B,delta,hAa,hbB,hbox,hdelta,max Q N,by omega,
    w/C,Real.pi*K/(2*c),w/2,Real.pi/C,Real.pi/c,
    div_pos hw hC,div_pos (mul_pos Real.pi_pos hK) (by positivity),
    by positivity,div_pos Real.pi_pos hC,div_pos Real.pi_pos hc,?_⟩
  intro l hl q hq
  have hqQ : Q≤q := (le_max_left Q N).trans hq
  have hqN : N≤q := (le_max_right Q N).trans hq
  have hq2 : 2≤q := hQ.trans hqQ
  have hqpos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hqn : (N:ℝ)≤q := by exact_mod_cast hqN
  have hlarge : Real.pi ≤ (c*(q:ℝ))*margin := by
    have hh := (div_lt_iff₀ (mul_pos hc hmargin)).mp (hN.trans_le hqn)
    nlinarith only [hh]
  have hleft : Real.pi ≤ (c*(q:ℝ))*(a-A) :=
    hlarge.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_pos hc hqpos).le)
  have hright : Real.pi ≤ (c*(q:ℝ))*(B-b) :=
    hlarge.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_pos hc hqpos).le)
  have H := hd l hl q hqQ
  constructor
  · intro x hx hxgap
    have hh := H.interior_every_gap a b hAa.le hbB.le hleft hright x hx hxgap
    have hinner : w*l/(C*(q:ℝ))=(w/C)*l/(q:ℝ) := by ring
    have houter : Real.pi*(K*l)/(2*(c*(q:ℝ)))=(Real.pi*K/(2*c))*l/(q:ℝ) := by ring
    have hgrowth : w*l/2=(w/2)*l := by ring
    rwa [hinner,houter,hgrowth] at hh
  · intro z hz y hy m hzm hym
    have hh := H.adjacent_center_spacing z y hz hy m hzm hym
    have heqC : Real.pi/(C*(q:ℝ))=(Real.pi/C)/(q:ℝ) := by ring
    have heqc : Real.pi/(c*(q:ℝ))=(Real.pi/c)/(q:ℝ) := by ring
    rwa [heqC,heqc] at hh

theorem discrete_uniform_gap_geometry :
    UniformGapGeometry (fun l q E => discreteCell E l (q-1))
      (fun l q E => -discreteEnergyPhase E l q) (Ioo (-2:ℝ) 2) := by
  apply uniform_geometry_of_data _ _ (fun l _ E => discreteAmplitude E l) _ isOpen_Ioo
  intro A B hAB hbox
  exact discrete_uniform_gap_data A B (hbox ⟨le_rfl,hAB⟩).1 (hbox ⟨hAB,le_rfl⟩).2 hAB

theorem continuum_uniform_gap_geometry :
    UniformGapGeometry (fun l q E => continuumPeriod E l q)
      (fun l q E => continuumEnergyPhase E l q)
      {E : ℝ | 0<E ∧ Real.sin (Real.sqrt E)≠0} := by
  have hopen : IsOpen {E : ℝ | 0<E ∧ Real.sin (Real.sqrt E)≠0} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_ne_fun (by fun_prop) continuous_const)
  apply uniform_geometry_of_data _ _ (fun l _ E => continuumAmplitude E l) _ hopen
  intro A B hAB hbox
  exact continuum_uniform_gap_data A B (hbox ⟨le_rfl,hAB⟩).1 hAB (fun E hE => (hbox hE).2)
end ACInstability.Floquet
