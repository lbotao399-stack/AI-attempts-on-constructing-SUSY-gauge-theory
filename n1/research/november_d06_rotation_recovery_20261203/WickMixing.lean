import Lean

namespace D06.WickMixing

/-- Only the scalar laws used in summing the source counterterms. -/
structure Scalars (R : Type u) where
  zero : R
  one : R
  plus : R → R → R
  times : R → R → R
  neg : R → R
  zero_plus : ∀ a, plus zero a = a
  plus_zero : ∀ a, plus a zero = a
  plus_assoc : ∀ a b c, plus (plus a b) c = plus a (plus b c)
  times_zero : ∀ a, times a zero = zero
  zero_times : ∀ a, times zero a = zero
  distrib_right : ∀ a b c, times a (plus b c) = plus (times a b) (times a c)
  distrib_left : ∀ a b c, times (plus a b) c = plus (times a c) (times b c)
  plus_neg : ∀ a, plus a (neg a) = zero

variable {R : Type u} (A : Scalars R)

def total : List R → R
  | [] => A.zero
  | a :: xs => A.plus a (total xs)

theorem total_append (xs ys : List R) :
    total A (xs ++ ys) = A.plus (total A xs) (total A ys) := by
  induction xs with
  | nil => simp [total, A.zero_plus]
  | cons x xs ih => simp [total, ih, A.plus_assoc]

theorem total_scaled (a : R) (xs : List R) :
    total A (xs.map (A.times a)) = A.times a (total A xs) := by
  induction xs with
  | nil => simp [total, A.times_zero]
  | cons x xs ih => simp [total, ih, A.distrib_right]

/-- For a fixed full Gaussian matching, enumerate every subset of its internal
    pairs that could have been supplied by the local Wick subtraction. -/
def terms : List (R × R) → List R
  | [] => [A.one]
  | (c, s) :: xs =>
    let tail := terms xs
    (tail.map (A.times c)) ++ (tail.map (A.times (A.neg s)))

def residual : List (R × R) → R
  | [] => A.one
  | (c, s) :: xs => A.times (A.plus c (A.neg s)) (residual xs)

theorem all_subsets (pairs : List (R × R)) :
    total A (terms A pairs) = residual A pairs := by
  induction pairs with
  | nil => simp [terms, total, residual, A.plus_zero]
  | cons pair xs ih =>
    rcases pair with ⟨c, s⟩
    simp only [terms, total_append, total_scaled, ih, residual, A.distrib_left]

theorem contribution_count (pairs : List (R × R)) :
    (terms A pairs).length = 2 ^ pairs.length := by
  induction pairs with
  | nil => simp [terms]
  | cons pair xs ih =>
    rcases pair with ⟨c, s⟩
    simp [terms, ih, Nat.pow_succ, Nat.mul_two]

/-- A single matched subtraction in a full Wick diagram kills it even in the
    presence of arbitrary other internal covariances/subtractions. -/
theorem matched_pair_kills (before after : List (R × R)) (v : R) :
    total A (terms A (before ++ ((v,v) :: after))) = A.zero := by
  rw [all_subsets]
  induction before with
  | nil => simp [residual, A.plus_neg, A.zero_times]
  | cons pair xs ih =>
    rcases pair with ⟨c, s⟩
    simp [residual, ih, A.times_zero]

#print axioms all_subsets
#print axioms contribution_count
#print axioms matched_pair_kills

end D06.WickMixing
