import Std

namespace RingCost

/-- Success weights p/d in common units, with error included in
the local charge. The second argument is a running global cap. -/
def bound (d n : Nat) : List (Nat × Nat) → Nat
  | [] => n
  | (p,e) :: xs => (d-p)*bound d n xs + d^xs.length * (p*e)

def miss (d : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (p,_) :: xs => (d-p)*miss d xs

def valid (d n : Nat) : List (Nat × Nat) → Nat → Prop
  | [], a => a ≤ n
  | (p,e) :: xs, a =>
      ∃ b, d*a ≤ (d-p)*b+p*e ∧ valid d n xs b

theorem telescope (d n : Nat) (xs : List (Nat × Nat)) (a : Nat)
    (h : valid d n xs a) : d^xs.length * a ≤ bound d n xs := by
  induction xs generalizing a with
  | nil => simpa [valid,bound] using h
  | cons x xs ih =>
    rcases x with ⟨p,e⟩
    rw [valid] at h
    obtain ⟨b,ha,hb⟩ := h
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,bound]
    apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
    rw [Nat.mul_add,Nat.mul_left_comm _ (d-p)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih b hb)) (Nat.le_refl _)

theorem uniform (d n H : Nat) (xs : List (Nat × Nat))
    (cap : ∀ x ∈ xs, x.1 ≤ d ∧ x.2 ≤ H) :
    bound d n xs ≤ miss d xs * n + d^xs.length * H := by
  induction xs with
  | nil => simp [bound,miss]
  | cons x xs ih =>
    have h := cap x (by simp)
    have h' := ih (fun y hy => cap y (List.mem_cons_of_mem _ hy))
    rcases x with ⟨p,e⟩
    change p ≤ d ∧ e ≤ H at h
    rw [bound,miss,List.length_cons,Nat.pow_succ]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ h')
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.2)))
    rw [Nat.mul_add, Nat.mul_assoc (d-p) (miss d xs), Nat.add_assoc,
        Nat.mul_left_comm (d-p) (d^xs.length), ← Nat.mul_add, ← Nat.add_mul,
        Nat.sub_add_cancel h.1, Nat.mul_assoc (d^xs.length)]
    exact Nat.le_refl _

end RingCost
