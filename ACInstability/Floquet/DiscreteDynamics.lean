module
public import ACInstability.Transfers.Recurrence
public import Mathlib.Tactic.Module
public import Mathlib.Topology.Algebra.Module.Basic

/-! Finite-step transfer propagation of vanishing forced recurrence errors.
This elementary Banach-space lemma is applied to actual residue slices of
ordinary Jacobi approximate eigenvectors. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology Matrix
namespace ACInstability.Floquet
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem recurrence_transfer_defects_tendsto_zero
    (v : ℕ → ℝ) (E : ℝ) (a : ℕ) (X Y : ℕ → ℕ → H)
    (hY : ∀ n j,Y (n+1) j=X n j)
    (herr : ∀ n,Tendsto (fun j => X (n+1) j-((E-v (a+n)) •X n j-Y n j))
      atTop (nhds 0)) (n : ℕ) :
    Tendsto (fun j => X n j-
      (Transfer.discreteTransferFrom v E a n 0 0 •X 0 j+
       Transfer.discreteTransferFrom v E a n 0 1 •Y 0 j)) atTop (nhds 0) ∧
    Tendsto (fun j => Y n j-
      (Transfer.discreteTransferFrom v E a n 1 0 •X 0 j+
       Transfer.discreteTransferFrom v E a n 1 1 •Y 0 j)) atTop (nhds 0) := by
  induction n with
  | zero =>
    constructor <;> simpa only [Transfer.discreteTransferFrom,Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0:Fin 2)≠1),Matrix.one_apply_ne (by decide : (1:Fin 2)≠0),
      one_smul,zero_smul,add_zero,zero_add,sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:H)) atTop (nhds 0))
  | succ n ih =>
    constructor
    · have hlim := (herr n).add ((ih.1.const_smul (E-v (a+n))).sub ih.2)
      have heq : (fun j =>
          (X (n+1) j-((E-v (a+n)) •X n j-Y n j))+
          ((E-v (a+n)) •(X n j-
             (Transfer.discreteTransferFrom v E a n 0 0 •X 0 j+
              Transfer.discreteTransferFrom v E a n 0 1 •Y 0 j))-
           (Y n j-(Transfer.discreteTransferFrom v E a n 1 0 •X 0 j+
              Transfer.discreteTransferFrom v E a n 1 1 •Y 0 j))))=
          (fun j => X (n+1) j-
            (Transfer.discreteTransferFrom v E a (n+1) 0 0 •X 0 j+
             Transfer.discreteTransferFrom v E a (n+1) 0 1 •Y 0 j)) := by
        funext j
        simp only [Transfer.discreteTransferFrom,ACInstability.discreteFree,
          Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,
          Matrix.cons_val_one,Matrix.head_cons,Matrix.cons_val_fin_one]
        module
      simpa only [heq,smul_zero,sub_zero,add_zero] using hlim
    · simpa only [hY,Transfer.discreteTransferFrom,ACInstability.discreteFree,
        Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.head_cons,Matrix.cons_val_fin_one,
        one_mul,zero_mul,add_zero] using ih.1

end ACInstability.Floquet
