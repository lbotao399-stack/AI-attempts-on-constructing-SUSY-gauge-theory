import Std

namespace JointContact

/-- Common units for the gauge factor (possibly including the mark
and design), the single clipped product, and an observed minor. -/
structure Atom where
  gauge : Nat
  weight : Nat
  minor : Nat

def total (f : Atom → Nat) : List Atom → Nat
  | [] => 0
  | a :: xs => a.gauge * f a + total f xs

theorem integrate (xs : List Atom) (f g : Atom → Nat) (a b : Nat)
    (h : ∀ x ∈ xs, a * f x ≤ b * g x) :
    a * total f xs ≤ b * total g xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [total,total,Nat.mul_add,Nat.mul_add b,Nat.mul_left_comm a x.gauge,
        Nat.mul_left_comm b x.gauge]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) hh

theorem clipped (xs : List Atom) (q L : Nat)
    (h : ∀ x ∈ xs, q * (x.weight * x.minor) ≤ L) :
    q * total (fun x => x.weight * x.minor) xs ≤
      L * total (fun _ => 1) xs :=
  integrate xs _ _ q L (fun x hx => by simpa using h x hx)

/-- (J6) in numerator form. The denominators cancel even with
zeros in the density and arbitrary correlation of all factors. -/
theorem conditioned (xs : List Atom) (q L d : Nat)
    (h : ∀ x ∈ xs, q * (x.weight * x.minor) ≤ L)
    (good : L * total (fun _ => 1) xs ≤ d * total Atom.weight xs) :
    q * total (fun x => x.weight * x.minor) xs ≤ d * total Atom.weight xs :=
  Nat.le_trans (clipped xs q L h) good

/-- Inverse price test from any subset of fillings. The parameter
b bounds the second-field price there and a its inverse mass. -/
theorem alternative (xs : List Atom) (L a b : Nat)
    (select : Atom → Nat)
    (frac : total (fun _ => 1) xs ≤ a * total select xs)
    (price : ∀ x ∈ xs, L * select x ≤ b * x.weight) :
    L * total (fun _ => 1) xs ≤ (a*b) * total Atom.weight xs := by
  apply Nat.le_trans (Nat.mul_le_mul_left L frac)
  rw [Nat.mul_left_comm, Nat.mul_assoc a b]
  exact Nat.mul_le_mul_left _ (integrate xs select Atom.weight L b price)

end JointContact
