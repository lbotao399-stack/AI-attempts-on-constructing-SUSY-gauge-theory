import ContactPowers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # The coincident-site colour sum

The distinct labels are pairs of a site and a colour. At a common site
there are three colours, and each surviving ordered list occurs once.
-/
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace Paper.Occupied
noncomputable section
variable {ι R : Type*} [DecidableEq ι] [Ring R]

def colourDiagonal (x : ι) (A : Fin 3 → R) (r : ℕ) : R :=
  2^r * ∑ c : Fin r → Fin 3, if (List.ofFn fun i => (x,c i)).Nodup then
    (List.ofFn fun i => A (c i)-1).prod else 0

private theorem sum_colour_succ {r : ℕ} (f : (Fin (r+1) → Fin 3) → R) :
    ∑ c, f c = ∑ a : Fin 3, ∑ c : Fin r → Fin 3, f (Fin.cons a c) := by
  rw [← (Fin.consEquiv (fun _ : Fin (r+1) => Fin 3)).sum_comp f,Fintype.sum_prod_type]
  rfl

private theorem sum_colour_zero (f : (Fin 0 → Fin 3) → R) :
    ∑ c, f c = f default :=
  (Fintype.sum_unique f).trans (congrArg f (Subsingleton.elim _ _))

variable (x : ι) (A : Fin 3 → R)

theorem colour_diagonal_vanish {r : ℕ} (hr : 4 ≤ r) : colourDiagonal x A r = 0 := by
  have h (c : Fin r → Fin 3) : ¬ (List.ofFn fun i => (x,c i)).Nodup := by
    intro hn
    have hi : Function.Injective c := fun i j hij => (List.nodup_ofFn.mp hn) (Prod.ext rfl hij)
    have hcard := Fintype.card_le_of_injective c hi
    rw [Fintype.card_fin,Fintype.card_fin] at hcard
    exact (Nat.not_succ_le_self 3) (hr.trans hcard)
  simp only [colourDiagonal,h,if_false,Finset.sum_const_zero,mul_zero]

variable (hc : ∀ i j, Commute (A i) (A j)) (h0 : ∀ i, A i ^ 2 = 0)
include hc in
private theorem shifted_commute (i j : Fin 3) : Commute (A i-1) (A j-1) :=
  ((hc i j).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)

include hc h0

theorem colour_diagonal_two :
    let B := 2*(A 0+A 1+A 2)-6
    colourDiagonal x A 2 = B^2+4*B+12 := by
  have e : (∑ c : Fin 2 → Fin 3, if (List.ofFn fun i => (x,c i)).Nodup then
      (List.ofFn fun i => A (c i)-1).prod else 0) =
      (2 : ℕ) • ((A 0-1)*(A 1-1)+(A 0-1)*(A 2-1)+(A 1-1)*(A 2-1)) := by
    simp only [sum_colour_succ,sum_colour_zero,List.ofFn_succ,List.ofFn_zero,
      Fin.cons_zero,Fin.cons_succ]
    conv_lhs =>
      simp [Fin.sum_univ_three,List.nodup_cons,
        (shifted_commute A hc 1 0).eq,(shifted_commute A hc 2 0).eq,(shifted_commute A hc 2 1).eq]
    abel
  dsimp only [colourDiagonal]
  rw [e,nsmul_eq_mul,← mul_assoc,show (2:R)^2 * (2:ℕ) = 8 by norm_num]
  exact contact_square _ _ _ (hc 0 1) (hc 0 2) (hc 1 2) (h0 0) (h0 1) (h0 2)

theorem colour_diagonal_three :
    let B := 2*(A 0+A 1+A 2)-6
    colourDiagonal x A 3 = B^3+12*B^2+60*B+96 := by
  have e : (∑ c : Fin 3 → Fin 3, if (List.ofFn fun i => (x,c i)).Nodup then
      (List.ofFn fun i => A (c i)-1).prod else 0) =
      (6 : ℕ) • ((A 0-1)*(A 1-1)*(A 2-1)) := by
    have h10 := shifted_commute A hc 1 0
    have h20 := shifted_commute A hc 2 0
    have h21 := shifted_commute A hc 2 1
    simp only [sum_colour_succ,sum_colour_zero,List.ofFn_succ,List.ofFn_zero,
      Fin.cons_zero,Fin.cons_succ]
    conv_lhs =>
      simp [Fin.sum_univ_three,List.nodup_cons,← mul_assoc,h10.eq,h20.eq,
        h10.right_comm,h20.right_comm,h21.right_comm]
    abel
  dsimp only [colourDiagonal]
  rw [e,nsmul_eq_mul,← mul_assoc,show (2:R)^3 * (6:ℕ) = 48 by norm_num]
  exact contact_cube _ _ _ (hc 0 1) (hc 0 2) (hc 1 2) (h0 0) (h0 1) (h0 2)

end
end Paper.Occupied
