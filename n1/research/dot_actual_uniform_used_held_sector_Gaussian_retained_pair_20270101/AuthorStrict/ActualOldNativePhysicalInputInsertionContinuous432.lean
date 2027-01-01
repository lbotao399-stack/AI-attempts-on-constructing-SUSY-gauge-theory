import ActualOldNativePhysicalInputInsertion432
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativePathJetPrice851 XuGap.ActualFrameRowMinimizer851
noncomputable section
variable {n:ℕ}[NeZero n]
theorem actualOldNativeFrameExpGroupContinuous432:
    Continuous (actualFrameExpGroup:(Fin 3→ℝ)→SU2):=by
  have hEmb:=actualOldCompactFundamentalContinuous432.isClosedEmbedding XuGap.ActualSU2HaarU01.mat_injective
  apply hEmb.isEmbedding.continuous_iff.mpr
  change Continuous (fun a:Fin 3→ℝ=>fundamental (actualFrameExpGroup a))
  simp_rw [actualFrameExpGroupMatrix]
  apply continuous_matrix
  intro i j
  exact (actualFrameExpEntrySmooth432 i j).continuous

theorem actualOldPhysicalInsertedFieldContinuous432(U:Config n):
    Continuous (actualOldPhysicalInsertedField432 U):=by
  apply continuous_pi
  intro e
  unfold actualOldPhysicalInsertedField432
  exact (actualOldNativeFrameExpGroupContinuous432.comp
    (continuous_pi (fun c=>continuous_apply (e,c)))).mul continuous_const

theorem actualOldPhysicalInsertedCurveContinuous432(U:Config n)(b:ActualFrameInput n):
    Continuous (fun t:ℝ=>actualOldPhysicalInsertedField432 U (t • b)):=
  (actualOldPhysicalInsertedFieldContinuous432 U).comp (continuous_id.smul continuous_const)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalInsertedFieldContinuous432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalInsertedCurveContinuous432
