import ActualOldThreeListPureSignedPath432

/-! A raw centered Majorana coordinate is not a signed-list constructor.
Its physical chirality comes from the actual diagonal Pplus/Pminus
primitive source, and zero coefficients do not delete structural reads. -/
namespace OriginalActualThreeListOpenPairPaths851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {f c : Type} [Fintype f] [DecidableEq f]

def actualOldPhysicalInputSide432 (χ : f → Bool) : ActualSlots f → Bool
 | .inl i => χ i
 | .inr (.inl (.inl _)) | .inr (.inr (.inl _)) => true
 | .inr (.inl (.inr _)) | .inr (.inr (.inr _)) => false

theorem actualOldCreationWrongCoeff432 (χ : f → Bool) (A J C : PathMatrix f f)
    (hA : ∀ i k, χ i = false → ∀ a : A.Path i k, A.coef i k a = 0)
    (i : ActualSlots f) (k : f) (h : actualOldPhysicalInputSide432 χ i = false)
    (p : (actualCreationPath A J C).Path k i) :
    (actualCreationPath A J C).coef k i p = 0 := by
  rcases i with i | (i | i)
  · change A.coef i p.1 p.2.1 * J.coef p.1 k p.2.2 = 0
    rw [hA i p.1 h p.2.1, zero_mul]
  · cases i with
    | inl i => simp [actualOldPhysicalInputSide432] at h
    | inr i => exact PEmpty.elim p
  · cases i with
    | inl i => simp [actualOldPhysicalInputSide432] at h
    | inr i => exact PEmpty.elim p

theorem actualOldRemovalWrongCoeff432 (χ : f → Bool) (A P : PathMatrix f f)
    (hA : ∀ i k, χ i = true → ∀ a : A.Path i k, A.coef i k a = 0)
    (i : ActualSlots f) (k : f) (h : actualOldPhysicalInputSide432 χ i = true)
    (p : (actualRemovalPath A P).Path i k) :
    (actualRemovalPath A P).coef i k p = 0 := by
  rcases i with i | (i | i)
  · exact hA i k h p
  · cases i with
    | inl i => exact PEmpty.elim p
    | inr i => simp [actualOldPhysicalInputSide432] at h
  · cases i with
    | inl i => exact PEmpty.elim p
    | inr i => simp [actualOldPhysicalInputSide432] at h

theorem actualOldOpenWrongCoeff432 (χ : f → Bool)
    (A J C B P : PathMatrix f f) (Ep : PathMatrix c f) (Eh : PathMatrix f c)
    (hA : ∀ i k, χ i = false → ∀ a : A.Path i k, A.coef i k a = 0)
    (hB : ∀ i k, χ i = true → ∀ a : B.Path i k, B.coef i k a = 0)
    (i : ActualSlots f) (o : SignedSlot c)
    (h : actualOldOutputSide432 o ≠ actualOldPhysicalInputSide432 χ i)
    (p : (actualOpenPath A J C B P Ep Eh).Path i o) :
    (actualOpenPath A J C B P Ep Eh).coef i o p = 0 := by
  cases o with
  | inl o =>
    have hi : actualOldPhysicalInputSide432 χ i = false := by
      cases e : actualOldPhysicalInputSide432 χ i
      · rfl
      · exact (h e.symm).elim
    change Ep.coef o p.1 p.2.1 * (actualCreationPath A J C).coef p.1 i p.2.2 = 0
    rw [actualOldCreationWrongCoeff432 χ A J C hA i p.1 hi p.2.2, mul_zero]
  | inr o =>
    have hi : actualOldPhysicalInputSide432 χ i = true := by
      cases e : actualOldPhysicalInputSide432 χ i
      · exact (h e.symm).elim
      · rfl
    change (actualRemovalPath B P).coef i p.1 p.2.1 * Eh.coef p.1 o p.2.2 = 0
    rw [actualOldRemovalWrongCoeff432 χ B P hB i p.1 hi p.2.1, zero_mul]

theorem actualOldOrderedWrongCoeff432 (χ : f → Bool) (A J C B P M Mc : PathMatrix f f)
    (hA : ∀ i k, χ i = false → ∀ a : A.Path i k, A.coef i k a = 0)
    (hB : ∀ i k, χ i = true → ∀ a : B.Path i k, B.coef i k a = 0)
    (i j : ActualSlots f)
    (h : actualOldPhysicalInputSide432 χ i = actualOldPhysicalInputSide432 χ j)
    (p : (orderedPath (actualRemovalPath B P) M Mc (actualCreationPath A J C)).Path i j) :
    (orderedPath (actualRemovalPath B P) M Mc (actualCreationPath A J C)).coef i j p = 0 := by
  rcases p with p | p
  · change ((actualRemovalPath B P).coef j p.2.1.1 p.2.1.2.1 *
        M.coef p.2.1.1 p.1 p.2.1.2.2) * (actualCreationPath A J C).coef p.1 i p.2.2 = 0
    cases e : actualOldPhysicalInputSide432 χ i
    · rw [actualOldCreationWrongCoeff432 χ A J C hA i _ e _, mul_zero]
    · rw [actualOldRemovalWrongCoeff432 χ B P hB j _ (h.symm.trans e) _, zero_mul, zero_mul]
  · change ((actualRemovalPath B P).coef i p.2.1.1 p.2.1.2.1 *
        Mc.coef p.2.1.1 p.1 p.2.1.2.2) * (actualCreationPath A J C).coef p.1 j p.2.2 = 0
    cases e : actualOldPhysicalInputSide432 χ i
    · rw [actualOldCreationWrongCoeff432 χ A J C hA j _ (h.symm.trans e) _, mul_zero]
    · rw [actualOldRemovalWrongCoeff432 χ B P hB i _ e _, zero_mul, zero_mul]

theorem actualOldContinuedWrongCoeff432 (χ : f → Bool) (A J C B P M Mc : PathMatrix f f)
    (hA : ∀ i k, χ i = false → ∀ a : A.Path i k, A.coef i k a = 0)
    (hB : ∀ i k, χ i = true → ∀ a : B.Path i k, B.coef i k a = 0)
    (i j : ActualSlots f)
    (h : actualOldPhysicalInputSide432 χ i = actualOldPhysicalInputSide432 χ j)
    (p : (actualContinuedPairPath A J C B P M Mc).Path i j) :
    (actualContinuedPairPath A J C B P M Mc).coef i j p = 0 := by
  let K := orderedPath (actualRemovalPath B P) M Mc (actualCreationPath A J C)
  change (chooseSource actualSide K i j).coef i j p = 0
  by_cases hs : actualSide i = actualSide j
  · simp only [chooseSource, if_pos hs] at p ⊢
    rcases p with p | p
    · change (1/2:ℂ) * K.coef i j p = 0
      rw [actualOldOrderedWrongCoeff432 χ A J C B P M Mc hA hB i j h p, mul_zero]
    · change (-1/2:ℂ) * K.coef j i p = 0
      rw [actualOldOrderedWrongCoeff432 χ A J C B P M Mc hA hB j i h.symm p, mul_zero]
  · simp only [chooseSource, if_neg hs] at p ⊢
    exact actualOldOrderedWrongCoeff432 χ A J C B P M Mc hA hB i j h p

end
end OriginalActualThreeListOpenPairPaths851
