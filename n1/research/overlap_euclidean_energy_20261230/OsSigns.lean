import OsPhase
import OsOrder

/-!
# The exact reversal factors include the odd and the even sectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} (R : Alphabet L) {h : List L → ℂ}

theorem unreverse (o : Ordered R h) (u v w : List L) :
    h (u ++ w.reverse ++ v) = sign (count R w) * h (u ++ w ++ v) := by
  induction w generalizing u with
  | nil => simp [count,sign]
  | cons a w t =>
    have e := across R o a u v w.reverse
    have j := t (u ++ [a])
    simp only [List.append_assoc,List.singleton_append,List.nil_append,List.cons_append,count_reverse] at e j
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.cons_append]
    rw [e,j,count,sign_add]
    have z : sign (R.rows a % 2) = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (R.rows a) with m | m <;> simp [m,sign]
    rw [z]
    ring

theorem parities (o : Ordered R h) (u v : Word R)
    (d : count R u.val % 2 ≠ count R v.val % 2) : kernel R h u v = 0 := by
  have a : count R (reflected R u.val ++ v.val) % 2 = 1 := by
    rw [count_append,reflected,count_reverse,count_map]
    omega
  rw [kernel,o.even _ a,mul_zero]

theorem signs : SignClaim := by
  refine ⟨phase_sign,?_⟩
  intro L R h o u v
  refine ⟨?_,parities R o u v⟩
  have e := unreverse R o [] v.val (u.val.map R.flip)
  rw [List.nil_append,List.nil_append,count_map] at e
  rw [kernel,reflected,e]

#print axioms OsReflection.unreverse
#print axioms OsReflection.parities
#print axioms OsReflection.signs
end OsReflection
