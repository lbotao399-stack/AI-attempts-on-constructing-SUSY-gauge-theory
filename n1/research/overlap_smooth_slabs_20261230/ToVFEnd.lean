import ToVFLaws
import ToVFExact

namespace GapWords

theorem frame : FrameClaim := by
  intro T L P R M m A F ψ h
  exact ⟨normalized F h,shrinks F h,probe_flip F h,probe_shift F h⟩

#print axioms GapWords.frame
end GapWords
