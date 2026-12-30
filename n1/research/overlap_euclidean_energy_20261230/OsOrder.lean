import OsClaim

/-!
# Move one homogeneous label through an ordered list using adjacent swaps
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} (R : Alphabet L) {h : List L → ℂ}

theorem count_append (u v : List L) : count R (u ++ v) = count R u + count R v := by
  induction u with
  | nil => simp [count]
  | cons a u t => simp only [List.cons_append,count,t,add_assoc]

theorem count_reverse (u : List L) : count R u.reverse = count R u := by
  induction u with
  | nil => rfl
  | cons a u t =>
    rw [List.reverse_cons,count_append,t]
    simp only [count,add_zero,zero_add,add_comm]

theorem count_map (u : List L) : count R (u.map R.flip) = count R u := by
  induction u with
  | nil => rfl
  | cons a u t => simp only [List.map_cons,count,R.rows_flip,t]

theorem across (o : Ordered R h) (a : L) (u v w : List L) :
    h (u ++ w ++ a :: v) = (-1 : ℂ)^((R.rows a % 2) * count R w) * h (u ++ a :: w ++ v) := by
  induction w generalizing u with
  | nil => simp [count]
  | cons b w t =>
    have m := t (u ++ [b])
    simp only [List.append_assoc,List.singleton_append,List.nil_append,List.cons_append] at m ⊢
    rw [m,o.swap u (w ++ v) b a,count,mul_add,pow_add]
    rw [mul_comm (R.rows b % 2) (R.rows a % 2)]
    ring

#print axioms OsReflection.count_append
#print axioms OsReflection.count_reverse
#print axioms OsReflection.count_map
#print axioms OsReflection.across
end OsReflection
