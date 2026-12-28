import XuGap.CrossedEvaluation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Original paired order in the actual exterior test space
-/

attribute [local instance] slot_nonzero
variable {n : ℕ} [NeZero n]

def labelAt (n : ℕ) [NeZero n] (k : ℕ) : Slot n :=
  (slotOrder n).symm (packed n (posAt _ k))

def packedRows (n : ℕ) [NeZero n] (k : ℕ) : Fin k → Test (Slot n) :=
  fun j => unitRow (labelAt n j.val)

theorem ordered_packed (k : ℕ) :
    orderRows (packedRows n k) = initialRows (packed n) k := by
  funext j i
  simp [orderRows,orderRow,packedRows,unitRow,Pi.single_apply,labelAt,initialRows,
    basisRow,eq_comm]

theorem row_pair (k : ℕ) (e : Even k) (h : k+2 ≤ slotCount n) :
    unitRow (labelAt n k) ᵥ* charge = unitRow (labelAt n (k+1)) := by
  rw [unitRow,Matrix.single_one_vecMul]
  funext j
  obtain ⟨i,rfl⟩ := (slotOrder n).symm.surjective j
  have t := congrFun (paired_charge n k e h) i
  simpa only [orderedMatrix,basisRow,unitRow,Pi.single_apply,labelAt,
    (slotOrder n).symm.injective.eq_iff,eq_comm] using t

theorem packed_blade (k : ℕ) :
    blade (packedRows n (k+2)) =
      raw (unitRow (labelAt n (k+1))) (raw (unitRow (labelAt n k)) (blade (packedRows n k))) := by
  rw [raw_apply,raw_apply,← blade_append]
  apply congrArg blade
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.addCases_left]
    rfl
  · intro j
    rw [Fin.addCases_right]
    fin_cases j <;> rfl

theorem label_ne (i j : ℕ) (h : i < j) (t : j < slotCount n) :
    labelAt n i ≠ labelAt n j := by
  intro g
  have m := congrArg Fin.val ((packed n).injective ((slotOrder n).symm.injective g))
  rw [posAt_val (show i < slotCount n by omega),posAt_val t] at m
  omega

theorem orthogonal_packed (i k : ℕ) (h : k ≤ i) (t : i < slotCount n) (j : Fin k) :
    unitRow (labelAt n i) ⬝ᵥ packedRows n k j = 0 := by
  rw [packedRows,unitRow,single_dotProduct,unitRow,Pi.single_apply]
  simp [label_ne j.val i (by omega) t,Ne.symm (label_ne j.val i (by omega) t)]

theorem packed_top (U : Config n) (e : Even n) :
    original U (blade (packedRows n (slotCount n))) = 1 := by
  rw [original,field_read]
  change orderedWord _ _ (orderedMatrix (majoranaMatrix U masslessTuning))
    (orderRows (packedRows n (slotCount n))) = 1
  rw [ordered_packed]
  have d : initialRows (packed n) (slotCount n) = fun j => basisRow (packed n j) := by
    funext i
    rw [initialRows,posAt_index]
  rw [d,top_word,packed_sign e]

#print axioms XuGap.OriginalMeasure.Occupied.ordered_packed
#print axioms XuGap.OriginalMeasure.Occupied.row_pair
#print axioms XuGap.OriginalMeasure.Occupied.packed_blade
#print axioms XuGap.OriginalMeasure.Occupied.label_ne
#print axioms XuGap.OriginalMeasure.Occupied.orthogonal_packed
#print axioms XuGap.OriginalMeasure.Occupied.packed_top

end XuGap.OriginalMeasure.Occupied
