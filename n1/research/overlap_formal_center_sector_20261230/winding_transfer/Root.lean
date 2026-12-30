import Tail
import Connected

/-! Finite comparison for a single anchor. The geometric witness and
post-cancellation bound are separate hypotheses for every retained record.
Image errors have their own allowance in the one-step inequality. -/
namespace WindingRoot
open WindingTail WindingCover

structure Record where
  boxes : List (List Nat)
  cost : Nat
  allowance : Nat

/-- Charge one factor of B² per complete group of h boxes. The integer h
allows an arbitrarily weak fixed spare exponential. -/
def Valid (n b D B h : Nat) (r : Record) : Prop :=
  loss B (r.boxes.length / h) * r.cost ≤ r.allowance ∧
  (∀ z ∈ r.boxes, z.length ≤ 2*b+1) ∧
  ((∃ (t : Nat) (f : Nat → Nat),
      n ≤ D * (f t + 1 - f 0) ∧
      (∀ j < t, f (j+1) ≤ f j + 1) ∧
      ∀ j ≤ t, f j % n ∈ r.boxes.flatten) ∨
   (∃ (p q : Nat) (support : List Nat),
      (∀ x ∈ support, x ∈ r.boxes.flatten) ∧ Connected n r.boxes ∧
      p ∈ support ∧ q ∈ support ∧ n ≤ D*(cycleDist n p q + 1)))

def exponent (n b D h : Nat) := n / (3*D*b*h)

theorem charge (n b D B h : Nat) (hn : 0 < n) (hb : 0 < b) (hd : 0 < D)
    (hB : 2 ≤ B) (hh : 0 < h) (r : Record) (valid : Valid n b D B h r) :
    loss B (exponent n b D h) * r.cost ≤ r.allowance := by
  obtain ⟨paid, size, witness⟩ := valid
  have hc : n / (3*D*b) ≤ r.boxes.length := by
    rcases witness with ⟨t, f, span, step, cov⟩ | ⟨p, q, support, cov, conn, hp, hq, span⟩
    · exact (diameter r.boxes n b D t f hn hb hd span step size cov).2
    · exact (connectedDiameter n p q b D support r.boxes hb size cov conn hp hq span).2
  have hfloor : exponent n b D h ≤ r.boxes.length / h := by
    rw [exponent, ← Nat.div_div_eq_div_mul]
    exact (Nat.le_div_iff_mul_le hh).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) hc)
  have hp : loss B (exponent n b D h) ≤ loss B (r.boxes.length / h) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 hfloor)
  exact Nat.le_trans (Nat.mul_le_mul_right _ hp) paid

theorem sum_charge (n b D B h : Nat) (hn : 0 < n) (hb : 0 < b) (hd : 0 < D)
    (hB : 2 ≤ B) (hh : 0 < h) (rs : List Record) (valid : ∀ r ∈ rs, Valid n b D B h r) :
    loss B (exponent n b D h) * (rs.map Record.cost).sum ≤ (rs.map Record.allowance).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have hp := charge n b D B h hn hb hd hB hh r (valid r (by simp))
    have ht := ih (fun x hx => valid x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add hp ht

/-- The cost of all records at a root is charged to a single budget.
The common bound A must cover both the allowances and the image term.
The only estimate made about shorter records is the assumed principal
bound K in the guarded inequality. -/
theorem anchored (L B K D h g A s d : Nat) (n b e image : Nat → Nat)
    (rs : Nat → List Record) (hL : 4 ≤ L) (hB : 2 ≤ B) (hd : 0 < D)
    (hh : 0 < h) (hk : 2*K ≤ loss B g)
    (start : g ≤ exponent (n s) (b s) D h) (terminal : e (s+d) = 0)
    (data : ∀ j, s ≤ j → j < s+d →
      0 < n j ∧ 0 < b j ∧ 0 < b (j+1) ∧ L*n j*b (j+1) ≤ 2*n (j+1)*b j ∧
      (∀ r ∈ rs j, Valid (n j) (b j) D B h r) ∧
      ((rs j).map Record.allowance).sum + image j ≤ A ∧
      (loss B (exponent (n (j+1)) (b (j+1)) D h) * e (j+1) ≤ 2*A →
       loss B (exponent (n j) (b j) D h) * e j ≤
         loss B (exponent (n j) (b j) D h) *
           (K * e (j+1) + ((rs j).map Record.cost).sum) + image j)) :
    loss B (exponent (n s) (b s) D h) * e s ≤ 2*A ∧
    2^d * (loss B (exponent (n s) (b s) D h) * e s) + 2*A ≤ 2^d * (2*A) := by
  apply fromRatios L B K g A s d n (fun j => 3*D*b j*h) e
    (fun j => ((rs j).map Record.allowance).sum + image j) hL hB hk start terminal
  intro j lo hi
  obtain ⟨hn, hb, hb', ratio, valid, budget, principal⟩ := data j lo hi
  have hD := Nat.mul_pos (show 0 < 3 by decide) hd
  refine ⟨Nat.mul_pos (Nat.mul_pos hD hb) hh, Nat.mul_pos (Nat.mul_pos hD hb') hh, ?_, budget, ?_⟩
  · change L*n j*(3*D*b (j+1)*h) ≤ 2*n (j+1)*(3*D*b j*h)
    calc
      _ = 3*D*h*(L*n j*b (j+1)) := by ac_rfl
      _ ≤ 3*D*h*(2*n (j+1)*b j) := Nat.mul_le_mul_left _ ratio
      _ = _ := by ac_rfl
  · intro guard
    apply Nat.le_trans (principal guard)
    rw [Nat.mul_add (loss _ _), Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_right
      (sum_charge _ _ _ _ _ hn hb hd hB hh _ valid) _) _

end WindingRoot
