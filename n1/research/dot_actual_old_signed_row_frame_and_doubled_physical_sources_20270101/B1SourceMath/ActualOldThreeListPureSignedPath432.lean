import OriginalActualThreeListOpenPairPaths851

/-! Only signed inherited/comparison inputs. The original raw Majorana slot
has BOTH creation and removal routes, and cannot be assigned a pure charge. -/
namespace OriginalActualThreeListOpenPairPaths851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {f c : Type} [Fintype f] [DecidableEq f]
def actualOldPureSignedSide432 : ActualSlots f → Option Bool
 | .inl _ => none
 | .inr (.inl (.inl _)) => some true
 | .inr (.inl (.inr _)) => some false
 | .inr (.inr (.inl _)) => some true
 | .inr (.inr (.inr _)) => some false

def actualOldOutputSide432 : SignedSlot c → Bool
 | .inl _ => true
 | .inr _ => false

theorem actualOldCreationPure432 (A J C : PathMatrix f f) (i : ActualSlots f) (k : f)
    (h : actualOldPureSignedSide432 i = some false) :
    IsEmpty ((actualCreationPath A J C).Path k i) := by
  rcases i with a | (a | b)
  · simp [actualOldPureSignedSide432] at h
  · cases a <;> simp [actualOldPureSignedSide432] at h
    exact ⟨fun p => PEmpty.elim p⟩
  · cases b <;> simp [actualOldPureSignedSide432] at h
    exact ⟨fun p => PEmpty.elim p⟩

theorem actualOldRemovalPure432 (A P : PathMatrix f f) (i : ActualSlots f) (k : f)
    (h : actualOldPureSignedSide432 i = some true) :
    IsEmpty ((actualRemovalPath A P).Path i k) := by
  rcases i with a | (a | b)
  · simp [actualOldPureSignedSide432] at h
  · cases a <;> simp [actualOldPureSignedSide432] at h
    exact ⟨fun p => PEmpty.elim p⟩
  · cases b <;> simp [actualOldPureSignedSide432] at h
    exact ⟨fun p => PEmpty.elim p⟩

theorem actualOldOpenPure432 [Fintype c]
    (A J C B P : PathMatrix f f) (Ep : PathMatrix c f) (Eh : PathMatrix f c)
    (i : ActualSlots f) (o : SignedSlot c) (b : Bool)
    (hi : actualOldPureSignedSide432 i = some b)
    (p : (actualOpenPath A J C B P Ep Eh).Path i o) :
    actualOldOutputSide432 o = b := by
  cases o with
  | inl o =>
    cases b
    · exact (actualOldCreationPure432 A J C i p.1 hi).false p.2.2
    · rfl
  | inr o =>
    cases b
    · rfl
    · exact (actualOldRemovalPure432 B P i p.1 hi).false p.2.1

theorem actualOldOrderedPure432 (A J C B P M Mc : PathMatrix f f)
    (i j : ActualSlots f) (b : Bool)
    (hi : actualOldPureSignedSide432 i = some b)
    (hj : actualOldPureSignedSide432 j = some b) :
    IsEmpty ((orderedPath (actualRemovalPath B P) M Mc (actualCreationPath A J C)).Path i j) := by
  constructor
  intro p
  rcases p with p | p
  · cases b
    · exact (actualOldCreationPure432 A J C i p.1 hi).false p.2.2
    · exact (actualOldRemovalPure432 B P j p.2.1.1 hj).false p.2.1.2.1
  · cases b
    · exact (actualOldCreationPure432 A J C j p.1 hj).false p.2.2
    · exact (actualOldRemovalPure432 B P i p.2.1.1 hi).false p.2.1.2.1

theorem actualOldContinuedPure432 (A J C B P M Mc : PathMatrix f f)
    (i j : ActualSlots f) (b : Bool)
    (hi : actualOldPureSignedSide432 i = some b)
    (hj : actualOldPureSignedSide432 j = some b) :
    IsEmpty ((actualContinuedPairPath A J C B P M Mc).Path i j) := by
  let K := orderedPath (actualRemovalPath B P) M Mc (actualCreationPath A J C)
  have hij := actualOldOrderedPure432 A J C B P M Mc i j b hi hj
  have hji := actualOldOrderedPure432 A J C B P M Mc j i b hj hi
  constructor
  intro p
  change (chooseSource actualSide K i j).Path i j at p
  by_cases h : actualSide i = actualSide j
  · simp only [chooseSource, if_pos h] at p
    change K.Path i j ⊕ K.Path j i at p
    exact p.elim hij.false hji.false
  · simp only [chooseSource, if_neg h] at p
    exact hij.false p

end
end OriginalActualThreeListOpenPairPaths851
