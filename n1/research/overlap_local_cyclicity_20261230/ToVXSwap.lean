import ToVXMove
import OsOrder

/-! Extract the first-in-time letter with the sign of its actual source order. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L : Type} {R : Alphabet L} {M : Motion R}
  {C : ℝ≥0 → Word R → Word R} {h : List L → ℂ}

theorem swap_entry (s : ∀ t w, (C t w).val = translate M (time t) w.val)
    (o : Ordered R h) (b u i : Word R) (p q : List L) (a : L) (τ : ℝ≥0)
    (e : b.val = p ++ a :: q) (g : (C τ u).val = p ++ q) :
    OsReflection.kernel R h i b =
      (-1 : ℂ) ^ ((R.rows a % 2) * count R p) * scalar R a i u *
        h (reflected R i.val ++ a :: translate M (time τ) u.val) := by
  rw [s] at g
  have j := congrArg (count R) g
  rw [count_shift,count_append] at j
  have k := across R o a (reflected R i.val) q p
  simp only [List.append_assoc,List.cons_append] at k
  have d : count R b.val = R.rows a % 2 + count R u.val := by
    rw [e,count_append,count,j]
    omega
  rw [OsReflection.kernel,d,e,k,g,scalar]
  ring

#print axioms GapWords.swap_entry
end GapWords
