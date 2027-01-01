import Std

namespace HardFloor

def mulAll : List Nat → Nat
  | [] => 1
  | x::xs => x * mulAll xs

theorem split (a b : List Nat) : mulAll (a ++ b) = mulAll a * mulAll b := by
  induction a with
  | nil => simp [mulAll]
  | cons x xs ih => simp only [List.cons_append, mulAll, ih, Nat.mul_assoc]

def clip (y : Nat) (a : List Nat) := mulAll (a.map (max y))

theorem clipSlots {y : Nat} (pairs : List (Nat × Nat))
    (h : ∀ p ∈ pairs, p.1 ≤ p.2 ∧ y ≤ p.2) :
    clip y (pairs.map Prod.fst) ≤ mulAll (pairs.map Prod.snd) := by
  induction pairs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hi := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [clip, List.map_cons, mulAll] at *
    exact Nat.mul_le_mul (Nat.max_le.mpr ⟨hx.2, hx.1⟩) hi

/-- A frame that maximizes at the witness gives a uniform
lower integrand even when the number above the cut changes. -/
theorem minor (y : Nat) (top low : List Nat) (p : Nat)
    (h : p ≤ mulAll top) :
    p*y^low.length ≤ clip y (top ++ low) := by
  have h₁ : mulAll top ≤ clip y top := by
    clear h
    induction top with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      simp only [clip, List.map_cons, mulAll] at *
      exact Nat.mul_le_mul (Nat.le_max_right _ _) ih
  have h₂ : y^low.length ≤ clip y low := by
    induction low with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      simp only [clip, List.length_cons, List.map_cons, mulAll, Nat.pow_succ] at *
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (Nat.le_max_left _ _) ih
  simp only [clip, List.map_append, split]
  exact Nat.mul_le_mul (Nat.le_trans h h₁) h₂

theorem attained (y : Nat) (top low : List Nat)
    (ht : ∀ x ∈ top, y < x) (hl : ∀ x ∈ low, x ≤ y) :
    clip y (top ++ low) = mulAll top*y^low.length := by
  have h₁ : clip y top = mulAll top := by
    induction top with
    | nil => rfl
    | cons x xs ih =>
      have le := Nat.le_of_lt (ht x (List.mem_cons_self ..))
      have eq := ih (fun v hv => ht v (List.mem_cons_of_mem _ hv))
      simp only [clip,List.map_cons, mulAll,Nat.max_eq_right le] at *
      rw [eq]
  have h₂ : clip y low = y^low.length := by
    induction low with
    | nil => rfl
    | cons x xs ih =>
      have le := hl x (List.mem_cons_self ..)
      have eq := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
      simp only [clip,List.map_cons,mulAll,List.length_cons,Nat.max_eq_left le] at *
      rw [eq,Nat.pow_succ,Nat.mul_comm]
  unfold clip at *
  rw [List.map_append,split,h₁,h₂]

theorem signCost (u l C : Nat) (hl : l ≤ C) :
    (1 + l*u^2)^2 ≤ (1+C)^2*(1+u^2)^2 := by
  rw [← Nat.mul_pow]
  have h₁ := Nat.mul_le_mul_right (u^2) hl
  have h : 1+l*u^2 ≤ (1+C)*(1+u^2) := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega
  exact Nat.pow_le_pow_left h 2

/-- Given cross-multiplied native and removal bounds, pay both
costs before conditioning. Here A is retained mass, U removed. -/
theorem retained (A U I p q L D E : Nat)
    (hx : D*U ≤ E*I) (h : q*L ≤ p*(A+U)) :
    D*(q*L) ≤ p*(D*A+E*I) := by
  have ha := Nat.mul_le_mul_left D h
  rw [Nat.mul_left_comm D p, Nat.mul_add D] at ha
  exact Nat.le_trans ha (Nat.mul_le_mul_left p (Nat.add_le_add_left hx _))

end HardFloor
