import Std

/- Exact arithmetic of the common-endpoint fiber comparison.
   Arbitrary finite sums, with no normalized mass or division. -/
namespace IndexPlacement

def tot {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

theorem mono {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    tot xs f ≤ tot xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem split {α : Type} (xs : List α) (f g : α → Nat) :
    tot xs (fun x => f x + g x) = tot xs f + tot xs g := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    change f a + g a + tot l _ = f a + tot l f + (g a + tot l g)
    rw [ih]
    omega

theorem scale {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    tot xs (fun x => k*f x) = k * tot xs f := by
  induction xs with
  | nil => exact (Nat.mul_zero k).symm
  | cons a l ih =>
    change k*f a + tot l _ = k * (f a + tot l f)
    rw [ih,Nat.mul_add]

theorem swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    tot xs (fun x => tot ys (f x)) = tot ys (fun y => tot xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons b ys ih => simpa [tot] using ih
  | cons a l ih =>
    change tot ys (f a) + tot l _ = tot ys (fun y => f a y + tot l (fun x => f x y))
    rw [ih,split]

/- num counts the high integral on a mask and den is the original
   minimal density. The sum may include multiple witnesses for the
   same high field. The kernel mass is evaluated at the final field. -/
theorem unionBound {α β : Type} (masks : List α) (fields : List β)
    (num : α → Nat) (den : β → Nat) (g : α → β → Nat) (a b L : Nat)
    (fiber : ∀ i ∈ masks, a * num i ≤ b * tot fields (fun x => den x * g i x))
    (kernel : ∀ x ∈ fields, tot masks (fun i => g i x) ≤ L) :
    a * tot masks num ≤ b * (L * tot fields den) := by
  have h := mono masks (fun i => a*num i)
    (fun i => b * tot fields (fun x => den x*g i x)) fiber
  rw [scale,scale,swap] at h
  apply Nat.le_trans h
  apply Nat.mul_le_mul_left
  rw [← scale]
  apply mono
  intro x hx
  rw [scale,Nat.mul_comm L]
  exact Nat.mul_le_mul_left _ (kernel x hx)

/- Decompose each kernel weight over sites. Geometric overlap is
   paid per site independently of the number of endpoints. -/
theorem siteBound {α β : Type} (masks : List α) (sites : List β)
    (w : α → β → Nat) (diag : β → Nat) (D : Nat)
    (overlap : ∀ x ∈ sites, tot masks (fun i => w i x) ≤ D) :
    tot masks (fun i => tot sites (fun x => diag x*w i x)) ≤ D * tot sites diag := by
  rw [swap,← scale]
  apply mono
  intro x hx
  rw [scale,Nat.mul_comm D]
  exact Nat.mul_le_mul_left _ (overlap x hx)

/- Integer budgets for R2 and R3 after multiplication by 200.
   alpha, theta are measured in common units 1/n. -/
def power (h flip theta alpha n : Int) : Int :=
  (4*(1-flip)-(h+2))*200*n + 200*theta + 75*alpha - 1152*(1+flip)*n

theorem casesAtFit (h f : Int) (bit : h = 0 ∨ h = 1) (flip : f = 0 ∨ f = 1)
    (allowed : f ≤ h) (theta alpha n : Int) :
    power h f theta alpha n =
      200*theta + 75*alpha -
        (if f = 1 then 2904 else if h = 0 then 752 else 952) * n := by
  rcases bit with rfl|rfl <;> rcases flip with rfl|rfl
  all_goals first | omega | (simp [power]; omega)

theorem uniformDecay (h f : Int) (bit : h = 0 ∨ h = 1) (flip : f = 0 ∨ f = 1)
    (allowed : f ≤ h) (theta alpha n : Int) (hn : 0 < n)
    (budget : 200*theta + 75*alpha < 752*n) :
    power h f theta alpha n < 0 := by
  rw [casesAtFit h f bit flip allowed]
  split
  · omega
  · split <;> omega

end IndexPlacement
