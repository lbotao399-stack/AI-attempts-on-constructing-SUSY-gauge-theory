import TargetWardExponential.Subwords
import TargetWardExponential.Numbers

/-! Only the empty-exterior table needs its unit entry. Equality after testing a combination on that table determines the entire combined number on the indicated word. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {L M S : Finset J} {A B : J → Table J} {b c u Z : Table J}
theorem restriction_iff (F G : Table J) :
    Agree S F G ↔ restrictTo S F = restrictTo S G := by
  constructor
  · intro h
    funext s
    by_cases e : s ⊆ S
    · simp [restrictTo,e,h s e]
    simp [restrictTo,e]
  intro h s w
  simpa [restrictTo,w] using congrFun h s

theorem cancel_reading (e : Z ∅ = 1) (v : Pure p Z)
    (h : Agree S (conv p b Z) (conv p c Z)) : Agree S b c := by
  rw [conv_swap p b Z v,conv_swap p c Z v,restriction_iff,restrict_word,restrict_word] at h
  exact (restriction_iff _ _).mpr (conv_left_cancel p (unit_part e S) h)

theorem read_log [Fintype J] (q : Disjoint L S)
    (v : Z ∅ = 1) (e : Pure p Z) (w : Ward p L S A b Z) :
    Agree S (act p L A (connected p Z)) b := by
  have z : connected p Z ∅ = 0 := series_empty p v _
  have t : Pure p (connected p Z) := even_series p e _
  apply cancel_reading p v e
  intro s h
  have r := exp_rule p (A:=A) z t (q.mono_right h)
  rw [exp_log p v e] at r
  exact ((congrFun (conv_swap p _ Z e) s).trans r.symm).trans (w s h)

theorem read_bracket {b' : Table J} (h : Disjoint L M) (q : Disjoint L S) (r : Disjoint M S)
    (a : Marked p L A) (d : Marked p M B) (t : Pure p b)
    (v : Ward p L (M ∪ S) A b Z) (w : Ward p M (L ∪ S) B c Z)
    (z : Z ∅ = 1) (k : Pure p Z)
    (e : Agree S (bracket p L A M B Z) (conv p b' Z)) :
    Agree S b' (act p L A c - act p M B b) := by
  apply cancel_reading p z k
  exact fun s l => (e s l).symm.trans (bracket_old p h q r a d t v w s l)

end
end TargetWardExponential

#print axioms TargetWardExponential.restriction_iff
#print axioms TargetWardExponential.cancel_reading
#print axioms TargetWardExponential.read_log
#print axioms TargetWardExponential.read_bracket
