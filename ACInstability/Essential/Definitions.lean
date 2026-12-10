/-
Copyright (c) 2026 Spectra Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Bornemann
-/
module
public import ACInstability.Essential.WeakCompact
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Standard singular/Weyl-sequence essential spectrum. The unbounded
definition and introduction lemmas are ported from
Spectra/SpectralTheory/Essential/Defs.lean, exact revision
8dbaaf6728d1342ae16acf79fd7eef7c59b37e63 (Apache-2.0).
The bounded version is the same definition on the full operator domain.
It is a spectral definition, independent of all transfer predicates. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Topology
open scoped InnerProductSpace LinearPMap
namespace ACInstability.Essential
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def essSpectrum {A : H →ₗ.[ℂ] H} (_hA : IsSelfAdjoint A) : Set ℝ :=
  {lam | ∃ ψ : ℕ → A.domain,
    Tendsto (fun n => ‖(ψ n : H)‖) atTop (nhds 1) ∧
    (∀ g : H, Tendsto (fun n => inner ℂ g (ψ n : H)) atTop (nhds 0)) ∧
    Tendsto (fun n => ‖A (ψ n)-(lam : ℂ) • (ψ n : H)‖) atTop (nhds 0)}

theorem mem_essSpectrum_of_seq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (lam : ℝ)
    (φ : ℕ → H) (hmem : ∀ n, φ n∈A.domain)
    (hnorm : Tendsto (fun n => ‖φ n‖) atTop (nhds 1))
    (hweak : ∀ g : H, Tendsto (fun n => inner ℂ g (φ n)) atTop (nhds 0))
    (heig : Tendsto (fun n => ‖A ⟨φ n,hmem n⟩-(lam : ℂ) • φ n‖) atTop (nhds 0)) :
    lam∈essSpectrum hA := ⟨fun n => ⟨φ n,hmem n⟩,hnorm,hweak,heig⟩

theorem mem_essSpectrum_of_orthonormal {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (lam : ℝ)
    (ψ : ℕ → A.domain) (hortho : Orthonormal ℂ (fun n => (ψ n : H)))
    (heig : Tendsto (fun n => ‖A (ψ n)-(lam : ℂ) • (ψ n : H)‖) atTop (nhds 0)) :
    lam∈essSpectrum hA := by
  refine ⟨ψ,?_,fun g => hortho.tendsto_inner_atTop_zero g,heig⟩
  have h1 : (fun n => ‖(ψ n : H)‖)=fun _ => (1 : ℝ) :=
    funext fun n => hortho.norm_eq_one n
  rw [h1]
  exact tendsto_const_nhds

def boundedEssSpectrum {A : H →L[ℂ] H} (_hA : IsSelfAdjoint A) : Set ℝ :=
  {lam | ∃ ψ : ℕ → H,
    Tendsto (fun n => ‖ψ n‖) atTop (nhds 1) ∧
    (∀ g : H, Tendsto (fun n => inner ℂ g (ψ n)) atTop (nhds 0)) ∧
    Tendsto (fun n => ‖A (ψ n)-(lam : ℂ) • ψ n‖) atTop (nhds 0)}

theorem boundedEssSpectrum_eq_full_domain {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hP : IsSelfAdjoint ((A : H →ₗ[ℂ] H).toPMap ⊤)) :
    boundedEssSpectrum hA=essSpectrum hP := by
  ext lam
  constructor
  · rintro ⟨ψ,hn,hw,he⟩
    exact ⟨fun n => ⟨ψ n,Submodule.mem_top⟩,hn,hw,he⟩
  · rintro ⟨ψ,hn,hw,he⟩
    exact ⟨fun n => (ψ n : H),hn,hw,he⟩

end ACInstability.Essential
