/-
Copyright (c) 2026 Lean Community. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Community
-/
module

public import ACInstability.Continuum.UnboundedBasic
public import Mathlib.Tactic.Linarith

/-!
# Closed derivative products and von Neumann's theorem

Ported proof subset from hilbert6/hilbert6 at
55a95a5601becacd418cd8d382593e004fbf8a29:
`Hilbert6/Spectral/Unbounded/Polar.lean` (product and von Neumann theorem),
with the range criterion from `Hilbert6/Spectral/Unbounded/Spectrum.lean`.
Original Apache-2.0 attribution retained. All proofs are checked under this
project's Lean/Mathlib4.35.0. This module supplies a genuine positive
self-adjoint realization for a concrete closed densely defined derivative;
it does not assume self-adjointness of the resulting second-order operator.
-/

@[expose] public noncomputable section
namespace ACInstability.Continuum
open scoped InnerProductSpace LinearPMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adjoint_eq_of_range_eq_top {S : H →ₗ.[ℂ] H} (hle : S ≤ S†) {mu : ℂ}
    (hr : range (subSmul S mu) = ⊤) (hk : ker (subSmul (S†) mu) = ⊥) : S† = S := by
  have hdom : S†.domain ≤ S.domain := fun ξ hξ => by
    obtain ⟨χ, hχ⟩ := mem_range.mp
      (hr ▸ Submodule.mem_top : subSmul (S†) mu ⟨ξ, hξ⟩ ∈ range (subSmul S mu))
    have hχ' : (χ : H) ∈ S†.domain := hle.1 χ.2
    have h0 : ξ - (χ : H) ∈ ker (subSmul (S†) mu) := by
      refine mem_ker.mpr ⟨S†.domain.sub_mem hξ hχ', ?_⟩
      change S† (⟨ξ, hξ⟩ - ⟨χ, hχ'⟩) - mu • (ξ - (χ : H)) = 0
      rw [LinearPMap.map_sub, ← hle.2 (x := χ) (y := ⟨χ, hχ'⟩) rfl, smul_sub,
        sub_sub_sub_comm]
      change subSmul (S†) mu ⟨ξ, hξ⟩ - subSmul S mu χ = 0
      rw [hχ, sub_self]
    rw [hk, Submodule.mem_bot, sub_eq_zero] at h0
    exact h0 ▸ χ.2
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)).symm


open scoped InnerProductSpace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/--
The product `B A` of two partial linear maps: its domain is
`{x ∈ Dom A | Ax ∈ Dom B}` and `(B A) x = B (A x)`. It is `B.comp` applied to the restriction of
`A` to the subspace `(Dom B).comap A`, pushed into `H`. The product need not be densely defined.

Implementation note: `pmapMul` takes complex-linear factors because every product the section
needs is linear. The antilinear Tomita operator is handled through the linear `S₀′ = C ∘ S₀`, and
composites with an antiunitary operator through `antiunitaryConj`, built from Mathlib's
semilinear `LinearPMap.comp` and `LinearMap.compPMap`.

Blueprint: def:product-of-unbounded-operators
-/
def pmapMul (B A : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  B.comp (A.domRestrict ((B.domain.comap A.toFun).map A.domain.subtype)) (fun p => by
    obtain ⟨q, hq, hpq⟩ := p.2.1
    rw [A.domRestrict_apply (y := q) hpq.symm]
    exact hq)

omit [CompleteSpace H] in
/--
The domain of the product `B A` is contained in the domain of `A`.

Blueprint: def:product-of-unbounded-operators
-/
theorem pmapMul_domain_le (B A : H →ₗ.[ℂ] H) : (pmapMul B A).domain ≤ A.domain :=
  fun _ hx => hx.2

omit [CompleteSpace H] in
/--
The domain of the product `B A` is `{x ∈ Dom A | Ax ∈ Dom B}`, and on it `(B A) x = B (A x)`.

Blueprint: def:product-of-unbounded-operators
-/
theorem mem_domain_pmapMul_iff (B A : H →ₗ.[ℂ] H) (x : H) :
    x ∈ (pmapMul B A).domain ↔ ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ ∈ B.domain :=
  ⟨fun ⟨⟨q, hq, hqx⟩, hx⟩ => ⟨hx, by subst hqx; exact hq⟩,
    fun ⟨hx, h⟩ => ⟨⟨⟨x, hx⟩, h, rfl⟩, hx⟩⟩

omit [CompleteSpace H] in
/--
The value of the product: for `x ∈ Dom(B A)`, `(B A) x = B (A x)`.

Blueprint: def:product-of-unbounded-operators
-/
theorem pmapMul_apply (B A : H →ₗ.[ℂ] H) (x : (pmapMul B A).domain)
    (hx : A ⟨x, pmapMul_domain_le B A x.2⟩ ∈ B.domain) :
    pmapMul B A x = B ⟨A ⟨x, pmapMul_domain_le B A x.2⟩, hx⟩ := by
  change B ⟨A.domRestrict _ x, _⟩ = _
  congr 2

omit [CompleteSpace H] in
/--
The graph of the product `B A` is the composite of the graphs: `(x, z) ∈ Γ(B A)` if and only if
there is `w` with `(x, w) ∈ Γ(A)` and `(w, z) ∈ Γ(B)`.

Blueprint: def:product-of-unbounded-operators
-/
theorem mem_graph_pmapMul_iff (B A : H →ₗ.[ℂ] H) (x z : H) :
    (x, z) ∈ (pmapMul B A).graph ↔ ∃ w, (x, w) ∈ A.graph ∧ (w, z) ∈ B.graph := by
  constructor
  · intro h
    obtain ⟨y, hy1, hy2⟩ := LinearPMap.mem_graph_iff _ |>.mp h
    obtain ⟨q, hq, hyq⟩ := y.2.1
    refine ⟨A q, ?_, ?_⟩
    · exact (LinearPMap.mem_graph_iff _).mpr ⟨q, hyq.trans hy1, rfl⟩
    · refine (LinearPMap.mem_graph_iff _).mpr ⟨⟨A q, hq⟩, rfl, ?_⟩
      rw [← hy2]
      change _ = B ⟨A.domRestrict _ y, _⟩
      congr 2
      exact (A.domRestrict_apply (y := q) hyq.symm).symm
  · rintro ⟨w, hxw, hwz⟩
    obtain ⟨q, hq1, hq2⟩ := (LinearPMap.mem_graph_iff _).mp hxw
    obtain ⟨r, hr1, hr2⟩ := (LinearPMap.mem_graph_iff _).mp hwz
    simp only at hq1 hq2 hr1 hr2
    have hd : (q : H) ∈ (pmapMul B A).domain :=
      ⟨⟨q, show A q ∈ B.domain from hq2 ▸ hr1 ▸ r.2, rfl⟩, q.2⟩
    refine (LinearPMap.mem_graph_iff _).mpr ⟨⟨q, hd⟩, hq1, ?_⟩
    rw [← hr2]
    change B ⟨A.domRestrict _ ⟨q, hd⟩, _⟩ = _
    congr 2
    exact (A.domRestrict_apply (x := ⟨q, hd⟩) (y := q) rfl).trans (hq2.trans hr1.symm)

/--
The operator `T†T`: the product of `T†` with `T`, with domain `{x ∈ Dom T | Tx ∈ Dom T†}` and
`(T†T) x = T† (T x)`.

Blueprint: def:adjoint-product-operator
-/
noncomputable def adjointMulSelf (T : H →ₗ.[ℂ] H) : H →ₗ.[ℂ] H :=
  pmapMul (T†) T

/-- Key existence lemma: `1 + T†T` maps onto `H`. -/
private theorem vN_key {T : H →ₗ.[ℂ] H} (hT : HasDenseDomain T) (hcl : T.IsClosed) (y : H) :
    ∃ x w z : H, (x, w) ∈ T.graph ∧ (w, z) ∈ T†.graph ∧ x + z = y := by
  let e : WithLp 2 (H × H) →ₗ[ℂ] H × H := (WithLp.linearEquiv 2 ℂ (H × H)).toLinearMap
  let G : Submodule ℂ (WithLp 2 (H × H)) := T.graph.comap e
  have hG : IsClosed (G : Set (WithLp 2 (H × H))) :=
    hcl.preimage (WithLp.prod_continuous_ofLp 2 H H)
  obtain ⟨⟨g, k⟩, ⟨hg, hk, hsum⟩, -⟩ := existsUnique_add_mem_orthogonal hG (WithLp.toLp 2 (y, 0))
  have hg' : ((WithLp.ofLp g).1, (WithLp.ofLp g).2) ∈ T.graph := hg
  have hk' : ∀ u v, (u, v) ∈ T.graph →
      ⟪u, (WithLp.ofLp k).1⟫_ℂ + ⟪v, (WithLp.ofLp k).2⟫_ℂ = 0 := by
    intro u v huv
    have := (Submodule.mem_orthogonal G k).mp hk (WithLp.toLp 2 (u, v)) huv
    simpa [WithLp.prod_inner_apply] using this
  have hadj : ((WithLp.ofLp k).2, -(WithLp.ofLp k).1) ∈ T†.graph := by
    rw [LinearPMap.adjoint_graph_eq_graph_adjoint hT, Submodule.mem_adjoint_iff]
    intro a b hab
    have := hk' a b hab
    simp only [inner_neg_right, sub_neg_eq_add]
    rw [add_comm]; exact this
  have h1 : y = (WithLp.ofLp g).1 + (WithLp.ofLp k).1 := by
    have := congrArg (fun p => (WithLp.ofLp p).1) hsum; simpa using this
  have h2 : (0 : H) = (WithLp.ofLp g).2 + (WithLp.ofLp k).2 := by
    have := congrArg (fun p => (WithLp.ofLp p).2) hsum; simpa using this
  refine ⟨(WithLp.ofLp g).1, (WithLp.ofLp g).2, (WithLp.ofLp k).1, hg', ?_, h1.symm⟩
  have hc : (WithLp.ofLp g).2 = -(WithLp.ofLp k).2 := eq_neg_of_add_eq_zero_left h2.symm
  rw [hc]
  convert T†.graph.neg_mem hadj using 1
  simp

/-- `⟪u, T†w⟫ = ⟪Tu, w⟫` in graph form. -/
private theorem vN_inner {T : H →ₗ.[ℂ] H} (hT : HasDenseDomain T) {w z u v : H}
    (hwz : (w, z) ∈ T†.graph) (huv : (u, v) ∈ T.graph) : ⟪u, z⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hT, Submodule.mem_adjoint_iff] at hwz
  exact (sub_eq_zero.mp (hwz u v huv)).symm

/-- von Neumann: for closed densely defined `T`, the operator `S = T†T` (characterised by its
graph) is self-adjoint, positive, and densely defined. -/
private theorem vN_main {T S : H →ₗ.[ℂ] H} (hT : HasDenseDomain T) (hcl : T.IsClosed)
    (hS : ∀ x z : H, (x, z) ∈ S.graph ↔ ∃ w, (x, w) ∈ T.graph ∧ (w, z) ∈ T†.graph) :
    IsSelfAdjoint S ∧ HasDenseDomain S ∧ IsPositive S ∧ ker (subSmul (S†) (-1)) = ⊥ := by
  -- for `x ∈ Dom S` and `(u, v) ∈ Γ(T)`: `⟪u, S x⟫ = ⟪v, T x⟫`
  have hinner : ∀ (x : S.domain) u v, (u, v) ∈ T.graph →
      ∃ w, (x.1, w) ∈ T.graph ∧ ⟪u, S x⟫_ℂ = ⟪v, w⟫_ℂ := by
    intro x u v huv
    obtain ⟨w, hxw, hwz⟩ := (hS _ _).mp (S.mem_graph x)
    exact ⟨w, hxw, vN_inner hT hwz huv⟩
  have hsym : IsSymmetric S := by
    intro x x'
    obtain ⟨w, hxw, -⟩ := (hS _ _).mp (S.mem_graph x)
    obtain ⟨w', hxw', e1⟩ := hinner x' x w hxw
    obtain ⟨w'', hxw'', e2⟩ := hinner x x' w' hxw'
    have : w'' = w := T.mem_graph_snd_inj hxw'' hxw rfl
    subst this
    rw [e1, ← inner_conj_symm (S x) (x' : H), e2, inner_conj_symm]
  have hpos : ∀ x : S.domain, ∃ w, (x.1, w) ∈ T.graph ∧ ⟪x.1, S x⟫_ℂ = ⟪w, w⟫_ℂ := by
    intro x
    obtain ⟨w, hxw, -⟩ := (hS _ _).mp (S.mem_graph x)
    obtain ⟨w', hxw', e⟩ := hinner x x w hxw
    exact ⟨w, hxw, (T.mem_graph_snd_inj hxw' hxw rfl) ▸ e⟩
  have hdense : HasDenseDomain S := by
    refine dense_iff_orthogonal_eq_bot.mpr (Submodule.eq_bot_iff _ |>.mpr fun y hy => ?_)
    obtain ⟨x, w, z, hxw, hwz, rfl⟩ := vN_key hT hcl y
    have hxS : (x, z) ∈ S.graph := (hS _ _).mpr ⟨w, hxw, hwz⟩
    obtain ⟨xs, hxs1, hxs2⟩ := S.mem_graph_iff.mp hxS
    simp only at hxs1 hxs2
    obtain ⟨w', hxw', e⟩ := hpos xs
    have hw : w' = w := T.mem_graph_snd_inj hxw' hxw hxs1
    rw [hxs1, hxs2, hw] at e
    have h0 : ⟪x, x + z⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ _).mp hy x (hxs1 ▸ xs.2))
    rw [inner_add_right, e] at h0
    have hre := congrArg Complex.re h0
    simp only [← RCLike.re_to_complex, map_add, map_zero, inner_self_eq_norm_sq] at hre
    have hx : x = 0 := by
      have := sq_nonneg ‖w‖; have := sq_nonneg ‖x‖
      exact norm_eq_zero.mp (by nlinarith)
    subst hx
    have hw0 : w = 0 := T.graph_fst_eq_zero_snd hxw rfl
    subst hw0
    simpa using T†.graph_fst_eq_zero_snd hwz rfl
  have hr : range (subSmul S (-1)) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun y => ?_
    obtain ⟨x, w, z, hxw, hwz, rfl⟩ := vN_key hT hcl y
    obtain ⟨xs, hxs1, hxs2⟩ := S.mem_graph_iff.mp ((hS _ _).mpr ⟨w, hxw, hwz⟩)
    refine mem_range.mpr ⟨⟨xs, xs.2⟩, ?_⟩
    change S xs - (-1 : ℂ) • (xs : H) = _
    simp only at hxs1 hxs2
    rw [hxs1, hxs2]; simp [add_comm]
  have hk : ker (subSmul (S†) (-1)) = ⊥ := by
    have := orthogonal_range_subSmul hdense (-1)
    rw [hr, Submodule.top_orthogonal_eq_bot] at this
    simpa using this.symm
  have hle : S ≤ S† := (isSymmetric_iff_le_adjoint hdense).mp hsym
  refine ⟨adjoint_eq_of_range_eq_top hle hr hk, hdense, ⟨hsym, fun x => ?_⟩, hk⟩
  obtain ⟨w, -, e⟩ := hpos x
  rw [e]
  exact inner_self_nonneg (𝕜 := ℂ)

/-- The graph characterisation of `T†T`. -/
private theorem vN_graph (T : H →ₗ.[ℂ] H) (x z : H) :
    (x, z) ∈ (adjointMulSelf T).graph ↔ ∃ w, (x, w) ∈ T.graph ∧ (w, z) ∈ T†.graph :=
  mem_graph_pmapMul_iff (T†) T x z

/--
For a closed, densely defined `T` and every `y ∈ H` there is `x ∈ Dom(T†T)` with
`x + T†T x = y`.

Blueprint: lmm:von-neumann-solvability
-/
theorem exists_add_adjointMulSelf_eq {T : H →ₗ.[ℂ] H} (hT : HasDenseDomain T)
    (hcl : T.IsClosed) (y : H) :
    ∃ x : (adjointMulSelf T).domain, (x : H) + adjointMulSelf T x = y := by
  obtain ⟨x, w, z, hxw, hwz, rfl⟩ := vN_key hT hcl y
  obtain ⟨xs, hxs1, hxs2⟩ :=
    (adjointMulSelf T).mem_graph_iff.mp ((vN_graph T _ _).mpr ⟨w, hxw, hwz⟩)
  exact ⟨xs, by simp only at hxs1 hxs2; rw [hxs1, hxs2]⟩

/--
For a densely defined `T`, `x ∈ Dom(T†T)` and `x' ∈ Dom T`, `⟪x', T†T x⟫ = ⟪T x', T x⟫`; in
particular `⟪x, T†T x⟫ = ‖T x‖²`.

Blueprint: lmm:von-neumann-form
-/
theorem inner_adjointMulSelf {T : H →ₗ.[ℂ] H} (hT : HasDenseDomain T)
    (x : (adjointMulSelf T).domain) :
    (∀ x' : T.domain, ⟪(x' : H), adjointMulSelf T x⟫_ℂ =
        ⟪T x', T ⟨x, pmapMul_domain_le _ _ x.2⟩⟫_ℂ) ∧
      ⟪(x : H), adjointMulSelf T x⟫_ℂ = (‖T ⟨x, pmapMul_domain_le _ _ x.2⟩‖ ^ 2 : ℂ) := by
  obtain ⟨w, hxw, hwz⟩ := (vN_graph T _ _).mp ((adjointMulSelf T).mem_graph x)
  have hw : w = T ⟨x, pmapMul_domain_le _ _ x.2⟩ :=
    T.mem_graph_snd_inj hxw (T.mem_graph ⟨x, pmapMul_domain_le _ _ x.2⟩) rfl
  subst hw
  have h1 : ∀ x' : T.domain, ⟪(x' : H), adjointMulSelf T x⟫_ℂ =
      ⟪T x', T ⟨x, pmapMul_domain_le _ _ x.2⟩⟫_ℂ := fun x' => vN_inner hT hwz (T.mem_graph x')
  refine ⟨h1, ?_⟩
  exact (h1 ⟨x, pmapMul_domain_le _ _ x.2⟩).trans (inner_self_eq_norm_sq_to_K _)

/--
For a closed, densely defined `T`, the domain of `T†T` is dense.

Blueprint: lmm:von-neumann-dense-domain
-/
theorem hasDenseDomain_adjointMulSelf {T : H →ₗ.[ℂ] H} (hT : HasDenseDomain T)
    (hcl : T.IsClosed) : HasDenseDomain (adjointMulSelf T) :=
  (vN_main hT hcl (vN_graph T)).2.1

/--
For a closed, densely defined `T`, the operator `D = T†T` is symmetric, `D†` extends `D`, and
`D` is positive.

Blueprint: lmm:von-neumann-symmetric-positive
-/
theorem adjointMulSelf_symmetric_positive {T : H →ₗ.[ℂ] H} (hT : HasDenseDomain T)
    (hcl : T.IsClosed) :
    IsSymmetric (adjointMulSelf T) ∧ adjointMulSelf T ≤ (adjointMulSelf T)† ∧
      IsPositive (adjointMulSelf T) := by
  obtain ⟨-, hd, hp, -⟩ := vN_main hT hcl (vN_graph T)
  exact ⟨hp.1, (isSymmetric_iff_le_adjoint hd).mp hp.1, hp⟩

/--
For a closed, densely defined `T` and `D = T†T`, the operator `D† + 1` is injective:
`Ker(D† - (-1)) = {0}`.

Blueprint: lmm:von-neumann-kernel
-/
theorem ker_subSmul_adjoint_adjointMulSelf {T : H →ₗ.[ℂ] H} (hT : HasDenseDomain T)
    (hcl : T.IsClosed) : ker (subSmul ((adjointMulSelf T)†) (-1)) = ⊥ :=
  (vN_main hT hcl (vN_graph T)).2.2.2

/--
**von Neumann's theorem.** For a closed, densely defined `T`, the operator `T†T` is
self-adjoint, densely defined and positive.

Blueprint: thrm:von-neumann-adjoint-product
-/
theorem isSelfAdjoint_adjointMulSelf {T : H →ₗ.[ℂ] H} (hT : HasDenseDomain T)
    (hcl : T.IsClosed) :
    IsSelfAdjoint (adjointMulSelf T) ∧ HasDenseDomain (adjointMulSelf T) ∧
      IsPositive (adjointMulSelf T) := by
  obtain ⟨h1, h2, h3, -⟩ := vN_main hT hcl (vN_graph T)
  exact ⟨h1, h2, h3⟩


end ACInstability.Continuum
