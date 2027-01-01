import ReadingFit.Arity

/-! An exact criterion for joint vanishing on a lower-closed list. It suffices to retain lower orders of the same arity, also at the last retained order. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

def Below (l : Word) (x : ArrayRow) : Prop :=
  ∀ j : Word, j.length = l.length → weight j < weight l → x j = 0

def Down (t : Word → Prop) : Prop :=
  ∀ l, t l → ∀ j : Word, j.length = l.length → weight j < weight l → t j

theorem below_restrict (l : Word) (x : ArrayRow) :
    Below l x ↔ Before weight (weight l) (restrict l.length x) := by
  constructor
  · intro h j hj
    by_cases v : j.length = l.length
    · simpa [restrict,v] using h j v hj
    · simp [restrict,v]
  · intro b j k v
    simpa [restrict,k] using b j v

variable {P : Symbol}

theorem AtOrigin.below (h : AtOrigin P) (l : Word) (x : ArrayRow) :
    Below l (tensor P x) ↔ Below l x := by
  rw [below_restrict,below_restrict,← h.through (restrict l.length x) (weight l),
    show tensor P (restrict l.length x) = restrict l.length (tensor P x)
      from funext (test_length P _ _)]

theorem AtOrigin.evaluation (h : AtOrigin P) {l : Word} {x : ArrayRow} (v : Below l x) :
    tensor P x l = x l := by
  rw [← length_eq P l x,h.all_slots _ _ ((below_restrict _ _).mp v)]
  simp [restrict]

theorem AtOrigin.list_iff (h : AtOrigin P) {t : Word → Prop} (d : Down t) (x : ArrayRow) :
    (∀ l, t l → tensor P x l = 0) ↔ (∀ l, t l → x l = 0) := by
  constructor
  · intro e l hl
    have a : Below l (tensor P x) := fun j k m => e j (d l hl j k m)
    exact (h.evaluation ((h.below _ _).mp a)).symm.trans (e l hl)
  · intro e l hl
    exact (h.evaluation (l:=l) (x:=x) fun j k m => e j (d l hl j k m)).trans (e l hl)

end ReadingFit

#print axioms ReadingFit.below_restrict
#print axioms ReadingFit.AtOrigin.below
#print axioms ReadingFit.AtOrigin.evaluation
#print axioms ReadingFit.AtOrigin.list_iff
