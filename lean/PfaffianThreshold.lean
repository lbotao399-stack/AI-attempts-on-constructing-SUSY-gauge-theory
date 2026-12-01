import Lean

namespace PfaffianThreshold

/-- A matching edge classified by its endpoints and chosen Taylor order.
An edge from a kinetic null row to another kinetic row has positive order,
encoded as the successor of the stored index. -/
inductive Edge where
  | regReg (order : Nat)
  | nullNull (orderMinusOne : Nat)
  | nullReg (orderMinusOne : Nat)
  | nullSource (order : Nat)
  | regSource (order : Nat)
  | sourceSource (order : Nat)

def nullSlots : Edge → Nat
  | .nullNull _ => 2
  | .nullReg _ | .nullSource _ => 1
  | _ => 0

def sourceSlots : Edge → Nat
  | .nullSource _ | .regSource _ => 1
  | .sourceSource _ => 2
  | _ => 0

def order : Edge → Nat
  | .regReg k | .nullSource k | .regSource k | .sourceSource k => k
  | .nullNull k | .nullReg k => k + 1

def minimal : Edge → Prop
  | .regReg k | .nullNull k | .nullSource k => k = 0
  | _ => False

theorem edge_bound (e : Edge) :
    nullSlots e ≤ sourceSlots e + 2 * order e := by
  cases e <;> simp [nullSlots, sourceSlots, order] <;> omega

theorem edge_equality (e : Edge) :
    nullSlots e = sourceSlots e + 2 * order e ↔ minimal e := by
  cases e <;> simp [nullSlots, sourceSlots, order, minimal] <;> omega

def count (f : Edge → Nat) (es : List Edge) : Nat := (es.map f).sum

theorem matching_bound (es : List Edge) :
    count nullSlots es ≤ count sourceSlots es + 2 * count order es := by
  induction es with
  | nil => decide
  | cons e es ih =>
    have he := edge_bound e
    simp only [count, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem matching_at_threshold (es : List Edge)
    (h : count nullSlots es = count sourceSlots es + 2 * count order es) :
    ∀ e ∈ es, minimal e := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := edge_bound e
    have ht := matching_bound es
    simp only [count, List.map_cons, List.sum_cons] at h
    have heq : nullSlots e = sourceSlots e + 2 * order e := by
      unfold count at ht
      omega
    have htq : count nullSlots es = count sourceSlots es + 2 * count order es := by
      unfold count
      omega
    intro x hx
    cases List.mem_cons.mp hx with
    | inl hex => subst x; exact (edge_equality e).mp heq
    | inr htail => exact ih htq x htail

/-- Pair exchange in the non-direct term of the leading adjacent swap.
The two orders have consecutive sign exponents. -/
theorem leading_swap_exponents (i j : Nat) (hne : i ≠ j) :
    let p := i+1+j-(if i<j then 1 else 0)
    let q := j+1+i-(if j<i then 1 else 0)
    p+1=q ∨ q+1=p := by
  dsimp
  by_cases h : i < j
  · have hj : ¬j < i := by omega
    rw [if_pos h, if_neg hj]
    omega
  · have hj : j < i := by omega
    rw [if_neg h, if_pos hj]
    omega

/-- The two deletion orders leave the same list, including repeated labels. -/
theorem erase_exchange {α : Type} (xs : List α) (i j : Nat) (h : i < j) :
    (xs.eraseIdx i).eraseIdx (j-1) = (xs.eraseIdx j).eraseIdx i := by
  induction xs generalizing i j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => rfl
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          have hij : i < j+1 := by omega
          simpa only [Nat.succ_sub_one, List.eraseIdx_cons_succ] using
            congrArg (List.cons x) (ih i (j+1) hij)

theorem leading_swap_signs (i j : Nat) (hne : i ≠ j) :
    (-1 : Int)^(i+1+j-(if i<j then 1 else 0)) =
      -((-1 : Int)^(j+1+i-(if j<i then 1 else 0))) := by
  obtain h | h := leading_swap_exponents i j hne
  · rw [← h, Int.pow_succ, Int.mul_neg, Int.mul_one, Int.neg_neg]
  · rw [← h, Int.pow_succ, Int.mul_neg, Int.mul_one]

#print axioms matching_bound
#print axioms matching_at_threshold
#print axioms leading_swap_signs
#print axioms erase_exchange

end PfaffianThreshold
