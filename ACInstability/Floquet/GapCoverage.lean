module

public import ACInstability.Floquet.GapCell

/-! Every actual gap meeting an interior energy box has one phase center;
its whole component has comparable width, and a fixed inner portion carries
an eigenvalue of modulus at least exp(c lambda). -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped Matrix Matrix.Norms.L2Operator
namespace ACInstability.Floquet
open Transfer

def ComponentGeometry (P : ℝ → Mat2) (phi : ℝ → ℝ)
    (innerWidth outerWidth growth : ℝ) (box : Set ℝ) (x : ℝ) : Prop :=
  ∃ z ∈ box, ∃ m : ℤ, phi z=(m:ℝ)*Real.pi ∧
    z ∈ connectedComponentIn (transferGapSet P) x ∧
    Icc (z-innerWidth) (z+innerWidth) ⊆ connectedComponentIn (transferGapSet P) x ∧
    connectedComponentIn (transferGapSet P) x ⊆ Icc (z-outerWidth) (z+outerWidth) ∧
    (∀ y ∈ Icc (z-innerWidth) (z+innerWidth),
      ∃ mu : ℂ, mu ∈ spectrum ℂ ((P y).map Complex.ofReal) ∧ Real.exp growth ≤ ‖mu‖) ∧
    (∀ y ∈ connectedComponentIn (transferGapSet P) x, ∀ n : ℤ,
      phi y=(n:ℝ)*Real.pi → y=z ∧ n=m)

theorem nearest_phase_center (t : ℝ) : ∃ m : ℤ,
    -(Real.pi/2) ≤ t-(m:ℝ)*Real.pi ∧ t-(m:ℝ)*Real.pi < Real.pi/2 := by
  have hlo := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((t+Real.pi/2)/Real.pi))
  have hhi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((t+Real.pi/2)/Real.pi))
  refine ⟨⌊(t+Real.pi/2)/Real.pi⌋,?_,?_⟩
  · linarith only [hlo]
  · nlinarith only [hhi]

theorem eigenvalue_of_hyperbolic_lower (A : Mat2) (hdet : A.det=1)
    (hgap : 1 < |Matrix.trace A/2|) (v : ℝ) (hv : v ≤ hyperbolicExponent A) :
    ∃ mu : ℂ, mu ∈ spectrum ℂ (A.map Complex.ofReal) ∧ Real.exp v ≤ ‖mu‖ := by
  obtain ⟨_,_,hspec,_⟩ := exact_hyperbolic_spectrum A hdet hgap
  obtain ⟨_,_,habs,_⟩ := hyperbolic_root_pair A hdet hgap
  refine ⟨((hyperbolicSign A*Real.exp (hyperbolicExponent A):ℝ):ℂ),?_,?_⟩
  · rw [show A.map Complex.ofReal=A.map (algebraMap ℝ ℂ) from rfl,hspec]
    simp
  · rw [Complex.norm_real,Real.norm_eq_abs,habs]
    exact Real.exp_le_exp.mpr hv

namespace QuantitativeGapData
variable {a b c C r s L : ℝ} {amp phi : ℝ → ℝ} {P : ℝ → Mat2}

theorem every_gap_component (h : QuantitativeGapData a b c C r s L amp phi P)
    (x : ℝ) (hx : x ∈ Icc a b) (hgap : x ∈ transferGapSet P)
    (hleft : phi a+Real.pi ≤ phi x) (hright : phi x+Real.pi ≤ phi b) :
    ComponentGeometry P phi (r/C) (Real.pi*s/(2*c)) (r/2) (Icc a b) x := by
  obtain ⟨m,hmlo,hmhi⟩ := nearest_phase_center (phi x)
  have hab : a≤b := hx.1.trans hx.2
  have hIvt := intermediate_value_Icc hab h.phase_cont
  have hwallrange :
      (m:ℝ)*Real.pi-Real.pi/2 ∈ Icc (phi a) (phi b) ∧
      (m:ℝ)*Real.pi ∈ Icc (phi a) (phi b) ∧
      (m:ℝ)*Real.pi+Real.pi/2 ∈ Icc (phi a) (phi b) := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hleft,hright,hmlo,hmhi,Real.pi_pos]
  obtain ⟨left,hl,hpl⟩ := hIvt hwallrange.1
  obtain ⟨z,hz,hpz⟩ := hIvt hwallrange.2.1
  obtain ⟨right,hr,hpr⟩ := hIvt hwallrange.2.2
  have hlx : left < x := by
    apply (h.phase_strictMonoOn.lt_iff_lt hl hx).mp
    have hle : phi left ≤ phi x := by rw [hpl]; linarith only [hmlo]
    apply lt_of_le_of_ne hle
    intro heq
    have hn := h.phase_wall_not_gap x hx m (Or.inl (heq.symm.trans hpl))
    exact hn hgap
  have hxr : x < right := by
    apply (h.phase_strictMonoOn.lt_iff_lt hx hr).mp
    rw [hpr]
    linarith only [hmhi]
  obtain ⟨hzc,hin,hout,hgrowth,hunique⟩ :=
    h.cell_component left z right hl hz hr m hpl hpz hpr x ⟨hlx,hxr⟩ hgap
  refine ⟨z,hz,m,hpz,hzc,hin,hout,?_,hunique⟩
  intro y hy
  have hyc := hin hy
  have hyg := connectedComponentIn_subset _ _ hyc
  have hybounds := component_between_barriers (transferGapSet P) x left right hgap hlx hxr
    (h.phase_wall_not_gap left hl m (Or.inl hpl))
    (h.phase_wall_not_gap right hr m (Or.inr hpr)) hyc
  have hyab : y ∈ Icc a b := ⟨hl.1.trans hybounds.1.le,hybounds.2.le.trans hr.2⟩
  exact eigenvalue_of_hyperbolic_lower (P y) (h.det_one y hyab) hyg (r/2) (hgrowth y hy)

/-- Moving to a larger regular box makes the endpoint margins automatic
uniformly for sufficiently large periods. -/
theorem interior_every_gap (h : QuantitativeGapData a b c C r s L amp phi P)
    (u v : ℝ) (hu : a≤u) (hv : v≤b)
    (hleft : Real.pi ≤ c*(u-a)) (hright : Real.pi ≤ c*(b-v))
    (x : ℝ) (hx : x ∈ Icc u v) (hg : x ∈ transferGapSet P) :
    ComponentGeometry P phi (r/C) (Real.pi*s/(2*c)) (r/2) (Icc a b) x := by
  have hxbox : x∈Icc a b := ⟨hu.trans hx.1,hx.2.trans hv⟩
  have hax := (h.phase_bounds a ⟨le_rfl,hu.trans (hx.1.trans (hx.2.trans hv))⟩ x hxbox hxbox.1).1
  have hxb := (h.phase_bounds x hxbox b ⟨hxbox.1.trans hxbox.2,le_rfl⟩ hxbox.2).1
  have hcl := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.1 a) h.c_pos.le
  have hcr := mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 b) h.c_pos.le
  exact h.every_gap_component x hxbox hg (by linarith only [hax,hleft,hcl])
    (by linarith only [hxb,hright,hcr])

end QuantitativeGapData
end ACInstability.Floquet
