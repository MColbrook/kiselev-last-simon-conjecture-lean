module

public import ACInstability.Floquet.UniformGeometry

/-! Literal separation of adjacent actual gap components. The hypotheses
are the already proved outer component bounds and adjacent-center bounds.
Shrinking the positive height threshold makes the two gap widths smaller
than half the center separation. -/

@[expose] public noncomputable section
open Set
namespace ACInstability.Floquet

theorem positive_gap_separation_threshold (delta d v : ℝ)
    (hdelta : 0<delta) (hd : 0<d) (hv : 0<v) :
    0<min delta (d/(4*v)) ∧ ∀ l∈Ioo (0:ℝ) (min delta (d/(4*v))),
      l<delta ∧ 4*v*l≤d := by
  refine ⟨lt_min hdelta (div_pos hd (by positivity)),?_⟩
  intro l hl
  refine ⟨hl.2.trans_le (min_le_left _ _),?_⟩
  have hh := (lt_div_iff₀ (show 0<4*v by positivity)).mp
    (hl.2.trans_le (min_le_right _ _))
  nlinarith only [hh]

/-- Every point of the left gap and every point of the next gap have
distance comparable to q⁻¹, not just their selected phase centers. -/
theorem adjacent_gap_components_separated
    (G : Set ℝ) (x x' z w v l d e q : ℝ) (hq : 0<q)
    (hheight : 4*v*l≤d)
    (hleft : connectedComponentIn G x ⊆ Icc (z-v*l/q) (z+v*l/q))
    (hright : connectedComponentIn G x' ⊆ Icc (w-v*l/q) (w+v*l/q))
    (hcenters : d/q≤w-z ∧ w-z≤e/q) :
    ∀ y∈connectedComponentIn G x, ∀ t∈connectedComponentIn G x',
      d/(2*q)≤t-y ∧ t-y≤(e+d/2)/q := by
  have hrad : 2*(v*l/q)≤d/(2*q) := by
    apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hq)).mpr
    have heq : 2*(v*l/q)*(2*q)=4*v*l := by field_simp;ring
    rwa [heq]
  intro y hy t ht
  have hyb := hleft hy
  have htb := hright ht
  constructor
  · calc
      d/(2*q)=d/q-d/(2*q) := by ring
      _ ≤ (w-z)-2*(v*l/q) := sub_le_sub hcenters.1 hrad
      _ ≤ t-y := by linarith only [hyb.2,htb.1]
  · calc
      t-y ≤ (w-z)+2*(v*l/q) := by linarith only [hyb.1,htb.2]
      _ ≤ e/q+d/(2*q) := add_le_add hcenters.2 hrad
      _ = (e+d/2)/q := by ring
end ACInstability.Floquet
