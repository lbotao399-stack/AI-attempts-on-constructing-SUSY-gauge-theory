import OrderedIndex.Eigenword

/-! A cutoff on the number of available fermion slots. The cost of a gluino is three in the doubled grading. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Sprint01
open LatticeCharacter
open LatticeDag.Compact MeasureTheory
namespace OrderedIndex

/-- A homogeneous bound on the word length is sufficient. Shorter terms
such as contact subtractions and constants are allowed. -/
def room (n d : ℕ) : Submodule ℂ (Obs n) :=
  Submodule.span ℂ {P | ∃ l : List (Slot n), 3 * l.length ≤ d ∧ P = Exchange.mon l}

variable {n a b : ℕ} [NeZero n]

omit [NeZero n] in
theorem basic {l : List (Slot n)} (h : 3 * l.length ≤ a) : Exchange.mon l ∈ room n a :=
  Submodule.subset_span ⟨l,h,rfl⟩

omit [NeZero n] in
theorem raise (h : a ≤ b) : room n a ≤ room n b := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,hl,rfl⟩
  exact basic (hl.trans h)

theorem room_one (d : ℕ) : (1 : Obs n) ∈ room n d := by
  rw [← Exchange.mon_nil]
  exact basic (by simp)

theorem room_mul {P Q : Obs n} (p : P ∈ room n a) (q : Q ∈ room n b) :
    P * Q ∈ room n (a+b) := by
  have h := Submodule.mul_mem_mul p q
  rw [room, room, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨l,hl,rfl⟩, _, ⟨t,ht,rfl⟩, rfl⟩
  exact ⟨l ++ t, by rw [List.length_append]; omega, (Exchange.mon_append l t).symm⟩

theorem room_row (f : Slot n → ℂ) : LatticeGap.row f ∈ room n 3 := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  simpa only [Exchange.mon_cons, Exchange.mon_nil, mul_one] using
    (basic (n := n) (l := [i]) (a := 3) (by simp))

end OrderedIndex

#print axioms OrderedIndex.basic
#print axioms OrderedIndex.raise
#print axioms OrderedIndex.room_one
#print axioms OrderedIndex.room_mul
#print axioms OrderedIndex.room_row
