import XuGap.Sprint13CloverPair

/-!
The fixed-history square of Retained (1), with the clover labels expanded.
J indexes both the choices for the extra coordinates and their assignments.
The line sum in the positive evaluation is taken separately in each factor.
-/

noncomputable section
namespace XuGap.Sprint13

structure History (S A E J : Type*) [Ring A] [Algebra ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  L : Letters S A
  out : J → A →ₗ[ℂ] E
  read : J → A →ₗ[ℂ] ℂ
  plus : Bool
  flip : J ≃ J

namespace History

variable {S A E J : Type*} [Ring A] [Algebra ℂ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype J]
  (H : History S A E J)

def empty (j : J) : ℝ := (H.read j 1).re
def onePair (x : Row S) (j : J) : ℝ :=
  (if H.plus then (1 : ℝ) else -1) * (H.read j (H.L.pair x)).re
def twoPairs (x y : Row S) (j : J) : ℝ := (H.read j (H.L.pair x * H.L.pair y)).re

/-- Exactly the needed instances of Square positivity and Retained (1).
The last identity has all four choices and all four assignments, including
both copies of the term with the labels assigned to the same side. -/
structure Retained : Prop where
  empty_nonneg : ∀ j, 0 ≤ H.empty j
  one_nonneg : ∀ x j, 0 ≤ H.onePair x j
  zero_rows : ∑ j, ‖H.out j 1‖ ^ 2 = ∑ j, H.empty j * H.empty (H.flip j)
  one_row : ∀ x, ∑ j, (‖H.out j (H.L.X x)‖ ^ 2 + ‖H.out j (H.L.X (K x))‖ ^ 2) =
    ∑ j, (H.onePair x j * H.empty (H.flip j) + H.empty j * H.onePair x (H.flip j))
  two_rows : ∀ x y, ∑ j, (‖H.out j (H.L.X x * H.L.X y)‖ ^ 2 +
      ‖H.out j (H.L.X x * H.L.X (K y))‖ ^ 2 +
      ‖H.out j (H.L.X (K x) * H.L.X y)‖ ^ 2 +
      ‖H.out j (H.L.X (K x) * H.L.X (K y))‖ ^ 2) =
    ∑ j, (H.twoPairs x y j * H.empty (H.flip j) +
      H.onePair x j * H.onePair y (H.flip j) + H.onePair y j * H.onePair x (H.flip j) +
      H.empty j * H.twoPairs x y (H.flip j))

def P (x : Row S) : ℝ := ∑ j, H.onePair x j
def P₀ : ℝ := ∑ j, H.empty j

theorem partner_square (h : H.Retained) (u : Row S) :
    ∑ j, ‖H.out j (H.L.pair u)‖ ^ 2 = ∑ j, H.onePair u j * H.onePair u (H.flip j) := by
  have e := h.two_rows u (K u)
  have d (j : J) : H.twoPairs u (K u) j = 0 := by simp [twoPairs, H.L.duplicate]
  have p (j : J) : H.onePair (K u) j = H.onePair u j := by rw [onePair, H.L.pair_partner, onePair]
  have a : H.L.X (K u) * H.L.X (K (K u)) = H.L.X u * H.L.X (K u) :=
    H.L.pair_partner u
  simp only [a] at e
  simp only [d, p, K_sq, map_neg, mul_neg, H.L.nil, neg_zero, map_zero,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_mul,
    zero_add, mul_zero, Finset.sum_add_distrib] at e
  unfold Letters.pair
  linarith

theorem convolution (p q : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) :
    ∑ j, p j * q (H.flip j) ≤ (∑ j, p j) * (∑ j, q j) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := q) (fun i _ => hq i) (Finset.mem_univ (H.flip j))) (hp j)

theorem partner_norm (h : H.Retained) (j : J) (u : Row S) :
    ‖H.out j (H.L.pair u)‖ ≤ H.P u := by
  have he : ‖H.out j (H.L.pair u)‖ ^ 2 ≤ (H.P u) ^ 2 := by
    calc
      _ ≤ ∑ i, ‖H.out i (H.L.pair u)‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ‖H.out i (H.L.pair u)‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ = _ := H.partner_square h u
      _ ≤ _ := by
        rw [sq]
        exact H.convolution _ _ (h.one_nonneg u) (h.one_nonneg u)
  exact le_of_sq_le_sq he (Finset.sum_nonneg fun i _ => h.one_nonneg u i)

theorem budget_sum (u v : Row S) :
    H.P (u + v) + H.P (u + -v) = 2 * (H.P u + H.P v) := by
  unfold P
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold onePair
  rw [← mul_add, ← Complex.add_re, ← map_add, H.L.pair_sum]
  simp only [map_add, Complex.add_re]
  ring

theorem difference_norm (h : H.Retained) (j : J) (u v : Row S) :
    ‖H.out j (H.L.pair (u + v) - H.L.pair (u + -v))‖ ≤ 2 * (H.P u + H.P v) := by
  rw [map_sub, ← H.budget_sum]
  exact (norm_sub_le ..).trans (add_le_add (H.partner_norm h j _) (H.partner_norm h j _))

/-- Only the two original single-row readings survive, with coefficient one.
No positivity estimate on two distinct, coincident clover pairs is used. -/
theorem ordered_norm (h : H.Retained) (j : J) (x y : Row S) :
    ‖H.out j (H.L.X x * H.L.X y)‖ ≤ H.P x + H.P y := by
  have r := H.difference_norm h j x (-K y)
  have i := H.difference_norm h j x (Complex.I • (-K y))
  have py : H.P (-K y) = H.P y := by
    have a : H.L.pair (-K y) = H.L.pair (K y) := by
      simp [Letters.pair, K_neg]
    simp only [P, onePair, a, H.L.pair_partner]
  have pi : H.P (Complex.I • (-K y)) = H.P y := by
    rw [← py]
    simp only [P, onePair, H.L.pair_I]
  rw [neg_neg, py] at r
  rw [pi] at i
  have e := congrArg (H.out j) (H.L.polarize x y)
  rw [map_smul, map_add, map_smul] at e
  have b := (congrArg norm e).le.trans (norm_add_le ..)
  rw [norm_smul, norm_smul, Complex.norm_I, one_mul] at b
  norm_num at b r i
  linarith

end History
end XuGap.Sprint13

#print axioms XuGap.Sprint13.History.partner_square
#print axioms XuGap.Sprint13.History.convolution
#print axioms XuGap.Sprint13.History.partner_norm
#print axioms XuGap.Sprint13.History.budget_sum
#print axioms XuGap.Sprint13.History.difference_norm
#print axioms XuGap.Sprint13.History.ordered_norm
