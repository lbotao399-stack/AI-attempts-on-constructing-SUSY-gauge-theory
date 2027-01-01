import Step05ActualNativeBasedBankUniformJet432

/-! The same finite actual ordered bank is smooth in all orders.
No bounds beyond the existing before-period degree4 price asserted. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff
variable {n:ℕ}[NeZero n]
local notation "V" => RawTopPhysicalPotential432 n

private theorem rawTopNativeActualOrderedMatrixProductSmoothTop432(fs:List (V→Mat2))
    (h:∀f∈fs,ContDiff ℝ ⊤ f):ContDiff ℝ ⊤ (rawTopNativeOrderedFunctionProduct432 fs):=by
  induction fs with
  | nil=>exact contDiff_const
  | cons f fs ih=>
    have hf:=h f (by simp)
    have hg:=ih (fun g hg=>h g (by simp [hg]))
    exact hf.mul hg

theorem rawTopNativeActualWordSmoothTop432(ds:List (RawTopNativePhysicalDescriptor432 n)):
    ContDiff ℝ ⊤ (fun A:V=>fundamental (rawTopNativeDescriptorProduct432 ds A)):=by
  simp_rw [rawTopNativeDescriptorProductMatrix432]
  apply rawTopNativeActualOrderedMatrixProductSmoothTop432
  intro f hf
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hf
  exact rawTopNativePhysicalDescriptorSmooth432 d

theorem rawTopNativeActualBasedBankSmoothTop432{I:Type}[Fintype I](r:Site n)(lift:I→LiftVector)(σ:FrameOrder):
    ContDiff ℝ ⊤ (rawTopNativeActualBasedBank432 r lift σ):=by
  apply contDiff_pi.mpr;intro x
  apply contDiff_pi.mpr;intro u
  apply contDiff_pi.mpr;intro o
  apply contDiff_pi.mpr;intro i
  apply contDiff_pi.mpr;intro j
  let ds:=rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable r lift σ) x u o
  have hs:=rawTopNativeActualWordSmoothTop432 ds
  have hp:ContDiff ℝ ⊤ (fun A:V=>actualFramePairMatrix (rawTopPhysicalRealFrame432 A 1)
      (actualOrderedFrameTable r lift σ) 0 x u o):=by
    simp_rw [rawTopNativeBasedPairDescriptorRead432 r lift σ x u o]
    exact hs
  exact (rawTopNativeMat2EntryCLM432 i j).contDiff.comp hp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualWordSmoothTop432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualBasedBankSmoothTop432
