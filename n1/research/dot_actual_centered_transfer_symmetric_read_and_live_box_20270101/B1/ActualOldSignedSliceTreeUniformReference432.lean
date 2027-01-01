import ActualOldSignedNativeAuxiliaryForestMove432
import ActualOldReverseUniformOuterReference432

/-! Original independent per-root slice order law, as part of
the actual whole reverse uniform-tag reference. The actual
physical likelihood is NOT put into this reference. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualStationaryCompleteRawRead944
  XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
open scoped BigOperators
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (cut:Paper.Lattice M)(h:ActualFirstSignedChannel432)

theorem actualOldSignedSliceTreeProductMove432
    (w w':Site M.val→FrameOrder→ℝ)
    (hw:∀y o,w' (actualOldSignedNativeOrientedStart432 cut h y)
      (actualOldSignedFrameOrderEquiv432 h o)=w y o)
    (t:Site M.val→FrameOrder):
    actualOldWholeTreeWeight432 (Equiv.refl _) w'
      (actualOldSignedTreeTagEquiv432 cut h t)=
    actualOldWholeTreeWeight432 (Equiv.refl _) w t:=by
  classical
  unfold actualOldWholeTreeWeight432
  rw [←(actualOldSignedNativeOrientedStartEquiv432 cut h).prod_comp]
  apply Finset.prod_congr rfl
  intro y _
  simpa [actualOldSignedTreeTagAt432] using hw y (t y)

/-- Original uniform independent actual order per root. -/
theorem actualOldSignedSliceTreeUniformWeight432(t:Site M.val→FrameOrder):
    actualOldWholeTreeWeight432 (Equiv.refl _)
      (fun (_:Site M.val)=>actualOldUniformReference432 FrameOrder)
      (actualOldSignedTreeTagEquiv432 cut h t)=
    actualOldWholeTreeWeight432 (Equiv.refl _)
      (fun (_:Site M.val)=>actualOldUniformReference432 FrameOrder) t:=by
  apply actualOldSignedSliceTreeProductMove432
  intro y o
  rfl

theorem actualOldSignedSliceTreeUniformSum432(F:(Site M.val→FrameOrder)→ℂ):
    (∑t:Site M.val→FrameOrder,
      (actualOldWholeTreeWeight432 (Equiv.refl _)
        (fun (_:Site M.val)=>actualOldUniformReference432 FrameOrder) t:ℂ)*F t)=
    ∑t:Site M.val→FrameOrder,
      (actualOldWholeTreeWeight432 (Equiv.refl _)
        (fun (_:Site M.val)=>actualOldUniformReference432 FrameOrder) t:ℂ)*
        F (actualOldSignedTreeTagEquiv432 cut h t):=by
  rw [←(actualOldSignedTreeTagEquiv432 cut h).sum_comp]
  simp_rw [actualOldSignedSliceTreeUniformWeight432]

end
end Step17Source.Occupied.Marked
