import ActualOldVisibleRetainedPhysicalGrade432
import ActualOldCompleteOneLabelArrayQuarter432
import ReadingFit.Letters

/-! The retained bare sample can be an actual linear read of several original
physical coefficients. Do not identify a probe index with an output basis
index, and do not apply the projected tensor P to this proof. The original
bare sample must be registered with the same completed one-label bank and
its nonzero spin-preserving read coefficients. -/
noncomputable section
open scoped BigOperators
open ReadingFit
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked
open XuGap.ActualExteriorCoefficientRead851
open OrderedIndex WeightTurn LatticeCharacter
namespace ActualOldVisiblePhysical432

variable {E O J : Type*} [Fintype E] [LinearOrder E]
    [Fintype O] [LinearOrder O] [Fintype J]

/-- A single genuine sample evaluation at fixed curvature probe, profile,
ordered spinor word and physical release. J indexes the complete actual finite
bare stencil/read choices, retaining repeats. Each row uses the specified
original complete selected bank, not a phase projection of the output. -/
theorem actualRetainedBareSampleMismatchZero432
    (q : E → ZMod 4) (ch : O → ZMod 4)
    (F : J → Finset E → CoeffExt (Out := O))
    (e : E) (o : J → Finset O) (s : J → ℂ)
    (hGrade : ∀ j, actualOldMarkedBankGrade432 q ch (F j))
    (v : ℂ) (l : ReadingFit.Word)
    (hRead : v = ∑ j, s j * actualOldMarkedOneLabelArray432 (F j) e (o j))
    (hSupport : ∀ j, s j ≠ 0 →
      actualOldQuarterCharacter432 (∑ i ∈ o j, ch i) = ReadingFit.phase l)
    (hMismatch : actualOldQuarterCharacter432 (q e) ≠ ReadingFit.phase l) :
    v = 0 := by
  rw [hRead]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : s j = 0
  · simp [h]
  · have hA : actualOldMarkedOneLabelArray432 (F j) e (o j) = 0 := by
      by_contra hA
      have hQ := actualOldMarkedOneLabelArrayCharge432 q ch (F j) (hGrade j) e (o j) hA
      exact hMismatch (by rw [← hQ]; exact hSupport j h)
    simp [hA]

def actualReadingFitAtomCharge432 (p : ReadingFit.Atom) : ZMod 4 :=
  if p.2.1.val < 2 then 1 else -1

theorem actualReadingFitWordCharge432 (l : ReadingFit.Word) :
    ReadingFit.phase l =
       actualOldQuarterCharacter432 ((l.map actualReadingFitAtomCharge432).sum) := by
  induction l with
  | nil => simp [ReadingFit.phase, actualOldQuarterCharacter432]
  | cons p l ih =>
      simp only [ReadingFit.phase,List.map_cons,List.prod_cons,List.sum_cons] at ih ⊢
      rw [ih,actualOldQuarterCharacterAdd432]
      congr 1
      by_cases h : p.2.1.val < 2 <;>
        simp [actualReadingFitAtomCharge432,spinPhase,actualOldQuarterCharacter432,
          h,Complex.I_sq,pow_succ]

/-- Exact output charge compare from the original physical stencil: when
a term is nonzero the ordered physical output word has each actual test
spinor's charge. Any canonical sign or coefficient is retained in s.
The actual signed side/physical spin decoder must prove this equality;
it does not follow from equal coincident sites or from projected P. -/
theorem actualRetainedBareSampleMismatchFromSlotCharge432
    (q : E → ZMod 4) (ch : O → ZMod 4)
    (F : J → Finset E → CoeffExt (Out := O))
    (e : E) (o : J → Finset O) (s : J → ℂ)
    (hGrade : ∀ j, actualOldMarkedBankGrade432 q ch (F j))
    (v : ℂ) (l : ReadingFit.Word)
    (hRead : v = ∑ j, s j * actualOldMarkedOneLabelArray432 (F j) e (o j))
    (hSlot : ∀ j, s j ≠ 0 →
      (∑ i ∈ o j, ch i) = (l.map actualReadingFitAtomCharge432).sum)
    (hMismatch : actualOldQuarterCharacter432 (q e) ≠ ReadingFit.phase l) :
    v = 0 :=
  actualRetainedBareSampleMismatchZero432 q ch F e o s hGrade v l hRead
    (fun j hj => by rw [hSlot j hj,actualReadingFitWordCharge432]) hMismatch

end ActualOldVisiblePhysical432
