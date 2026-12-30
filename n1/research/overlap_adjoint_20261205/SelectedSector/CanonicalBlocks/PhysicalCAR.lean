import CanonicalBlocks.Mode
import GroupedPaths.PhysicalWord

/-! Extract the unit canonical contact from the literal rectangular matrix. The entire comparison list uses the same occupied oblique transfer as every mixed entry. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948 GroupedPaths
open scoped Matrix
variable {F : Type} [Fintype F] [DecidableEq F]
    (Pplus J Pminus P M : Matrix F F ℂ)

def inject (F : Type) : F × Bool ↪ ActualSlots F where
  toFun := fun t => Sum.inr (Sum.inr (if t.2 then Sum.inl t.1 else Sum.inr t.1))
  inj' := by
    rintro ⟨i,u⟩ ⟨j,v⟩
    cases u <;> cases v <;> simp

def orderedTable := orderedContract M (actualCreation Pplus J P) (actualRemoval Pminus P)

def original (i j : ActualSlots F) :=
  if actualSide i = .comparison ∧ actualSide j = .comparison then
    orderedTable Pplus J Pminus P M i j
  else physicalPair Pplus J Pminus P M i j

omit [Fintype F] [DecidableEq F] in
theorem side (t : F × Bool) : actualSide (inject F t) = .comparison := rfl

theorem comparison_entry (i j : F × Bool) :
    (actualRemoval Pminus P * actualCreation Pplus J P) (inject F i) (inject F j) =
      if i.1 = j.1 ∧ i.2 = false ∧ j.2 = true then 1 else 0 := by
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  cases u <;> cases v <;> simp [inject,actualCreation,actualRemoval,comparisonCreation,
    comparisonRemoval,Matrix.mul_apply,Matrix.one_apply]

theorem car_entry (i j : F × Bool) :
    orderedTable Pplus J Pminus P M (inject F i) (inject F j) +
      orderedTable Pplus J Pminus P M (inject F j) (inject F i) =
        if i.1 = j.1 ∧ i.2 ≠ j.2 then 1 else 0 := by
  have h := congrArg (fun a : Matrix (ActualSlots F) (ActualSlots F) ℂ =>
    a (inject F i) (inject F j))
    (rectangular_pair_CAR M (actualCreation Pplus J P) (actualRemoval Pminus P))
  simp only [Matrix.add_apply,Matrix.transpose_apply,comparison_entry] at h
  unfold orderedTable
  rw [h]
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  cases u <;> cases v <;> simp [eq_comm]

theorem realization :
    comparison (original Pplus J Pminus P M) (physicalPair Pplus J Pminus P M) (inject F) := by
  constructor
  · intro i j
    simp only [original,side,and_self,if_true]
    exact car_entry Pplus J Pminus P M i j
  · intro i j
    simp only [original,side,and_self,if_true,physicalPair,continuedPair]
    rfl

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.inject
#print axioms XuGap.CanonicalBlocks.orderedTable
#print axioms XuGap.CanonicalBlocks.original
#print axioms XuGap.CanonicalBlocks.side
#print axioms XuGap.CanonicalBlocks.comparison_entry
#print axioms XuGap.CanonicalBlocks.car_entry
#print axioms XuGap.CanonicalBlocks.realization
