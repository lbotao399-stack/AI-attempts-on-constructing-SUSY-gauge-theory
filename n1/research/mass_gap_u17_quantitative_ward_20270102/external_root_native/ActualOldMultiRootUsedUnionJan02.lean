import B7ActualOldComponentExplicitUsedMarginal432
import ActualOriginalMaskFrozenCommonFineJan02

/-! Actual same-window Used union for source-added raw/explicit Z reads.
Source-only until native import replay. Extending Used does not change
outer sample, physical field, or actual principal covariance. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]
variable {I : Type} [Fintype I] [DecidableEq I]

theorem actualOldMultiRootCoordinatesUnionJan02
    (w : Windows I (Link n × Fin 3))
    (Sraw Traw : Finset (Link n)) (Zreads Wreads : Finset I) :
    actualOldComponentCoordinates432 w (Sraw ∪ Traw) (Zreads ∪ Wreads) =
      actualOldComponentCoordinates432 w Sraw Zreads ∪
      actualOldComponentCoordinates432 w Traw Wreads := by
  ext i
  simp only [actualOldComponentCoordinates432,Finset.mem_union,
    actualOldUsedCoordinates_mem432]
  tauto

def actualSourceUsedRestrictionJan02 (U K:Finset I) (h:U⊆K)
    (z:K→ℝ) : U→ℝ := fun x=>z ⟨x.val,h x.property⟩

theorem actualSourceNestedCompletionJan02
    (U K:Finset I)(h:U⊆K)(z:K→ℝ)(unused:I→ℝ):
    actualHeldCompletion U (actualSourceUsedRestrictionJan02 U K h z)
      (actualHeldCompletion K z unused) =
      actualHeldCompletion K z unused := by
  funext i
  by_cases hi:i∈U
  · simp [actualHeldCompletion,hi,h hi,actualSourceUsedRestrictionJan02]
  · simp [actualHeldCompletion,hi]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldMultiRootCoordinatesUnionJan02
#print axioms Step17Source.Occupied.Marked.actualSourceNestedCompletionJan02
