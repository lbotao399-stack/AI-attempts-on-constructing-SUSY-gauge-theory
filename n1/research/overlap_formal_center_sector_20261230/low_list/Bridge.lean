import Powers
import Square

namespace LowList

/-- Evaluate through coefficient index k (possibly larger than the degree). -/
def evalThrough (m : Nat) (xs : List Row) (x k : Nat) : Nat :=
  sumTo (fun r => coeff m xs r * x^r) k

theorem eval_zero_idx (m : Nat) (xs : List Row) (x : Nat) :
    evalThrough m xs x 0 = coeff m xs 0 := by
  simp [evalThrough, sumTo]

theorem eval_next (m : Nat) (xs : List Row) (x k : Nat) :
    evalThrough m xs x (k+1) =
      evalThrough m xs x k + coeff m xs (k+1) * x^(k+1) := by
  rfl

theorem eval_cons (m : Nat) (a : Row) (xs : List Row) (x k : Nat) :
    evalThrough m (a::xs) x (k+1) =
      a.2^m * evalThrough m xs x (k+1) + x * evalThrough m xs x k := by
  induction k with
  | zero =>
    rw [eval_next, eval_next, eval_zero_idx, eval_zero_idx, coeff, coeff]
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul, Nat.add_mul, Nat.mul_add]
    ac_rfl
  | succ k ih =>
    rw [eval_next, ih, eval_next m xs x (k+1), coeff]
    rw [eval_next m xs x k]
    simp only [Nat.add_mul, Nat.mul_add, Nat.pow_succ]
    ac_rfl

theorem eval_to_G (m : Nat) (xs : List Row) (x : Nat) :
    (evalThrough m xs x xs.length : Int) =
      G (xs.map (fun a => (a.2 : Int))) m x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, eval_cons, eval_next, coeff_over _ _ _ (Nat.lt_succ_self _)]
    rw [Nat.zero_mul, Nat.add_zero, ← Nat.add_mul]
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_pow, ih, List.map_cons, G]

theorem eval_doubled (m : Nat) (xs : List Row) (x : Nat) :
    let us := xs.map (fun a => (a.2 : Int))
    (evalThrough (2*m) xs x xs.length : Int) =
      E us m (-(x : Int)) ^ 2 + (x : Int) * O us m (-(x : Int)) ^ 2 := by
  rw [eval_to_G, graeffe_parts]

end LowList
