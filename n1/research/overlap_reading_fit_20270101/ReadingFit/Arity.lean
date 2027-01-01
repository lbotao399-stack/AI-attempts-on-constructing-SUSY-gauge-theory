import ReadingFit.Joint

/-! Projecting a word never changes the number of slots. This keeps the empty scalar and the two parities separate. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

def restrict (k : ℕ) (x : ArrayRow) (l : Word) := if l.length = k then x l else 0

theorem test_length (P : Symbol) (k : ℕ) (x : ArrayRow) (l : Word) :
    tensor P (restrict k x) l = restrict k (tensor P x) l := by
  induction l generalizing k x with
  | nil => simp [restrict,empty_test]
  | cons p l ih =>
    cases k with
    | zero =>
      have h (q : Atom) : fixFirst q (restrict 0 x) = 0 := by
        ext z
        change restrict 0 x (q :: z) = 0
        simp [restrict]
      rw [test_cons]
      simp [restrict,h]
      exact congrFun (map_zero (slot P)) p
    | succ k =>
      have h (q : Atom) : fixFirst q (restrict (k+1) x) = restrict k (fixFirst q x) := by
        funext z
        change restrict (k+1) x (q::z) = _
        simp [restrict,fixFirst]
      rw [test_cons]
      simp_rw [h,ih]
      by_cases hl : l.length = k
      · simp [restrict,hl,test_cons]
      · simp [restrict,hl]
        exact congrFun (map_zero (slot P)) p

theorem length_eq (P : Symbol) (l : Word) (x : ArrayRow) :
    tensor P (restrict l.length x) l = tensor P x l := by
  rw [test_length]
  simp [restrict]

end ReadingFit

#print axioms ReadingFit.test_length
#print axioms ReadingFit.length_eq
