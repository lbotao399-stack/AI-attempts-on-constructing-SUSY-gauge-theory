import ActualFirstRawMeasuredFlatDQDirect432

/-! Actual first shared-table raw compact predictor at the physical
flat MID input. Same original successful raw branch, true preliminary-
dressed IFT and normalized J-fold sample mean. Its derivative is
literally the original B1 protected reference rootedBond for any
physical input direction, before hard two-link composition. No fitted
matrix K1 or independent chosen DQ. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators ContDiff Topology
open Filter
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}{step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (P:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
  (member:Link M.val→TagB→I)
  (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
  (δF δQ Cn:ℝ)
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "V"=>Fin 3→ℝ
local notation "S"=>I→V
local notation "A0"=>ActualFrameInput N.val
local notation "E"=>A0×Z×Z
local notation "U0"=>(fun (_:Link N.val)=>(1:SU2))
local notation "Uf"=>actualOldPhysicalInsertedField432 U0

theorem actualFirstRawMeasuredFlatValue432
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδ:0<δF)(hQ:0<δQ)(e:Link M.val)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d)
    : fundamental (rawPredictor432 G U0 a b hδQ e)=1:=by
  have hH:IsUnit (actualOldBasedJacobian432 (actualOldBasedFlatBank432 (I:=I)) 0).det:=by
    rw [actualOldBasedFlatJacobianEqH0432]
    exact Matrix.isUnit_det_of_right_inverse frameH0RightInverse
  obtain ⟨ψ,hψ0,hψ,hψY,hUniq⟩:=actualOldNativeJointBasedFrameIFT432 _ 0 rawTopNativeBasedFlatStationary432 hH
  obtain ⟨rad,_,φ,hφ0,hφ,hUnique⟩:=rawTopNativeFixedSampleCenter432 (D:=I)
  let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  have hG:=actualFirstRawProtectedNormalizedMeanGerm432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
    ψ hψ0 hUniq φ hφ0 hφ rad hUnique a b hδQ hδ hQ e hMember
  have hg:=hG.self_of_nhds
  change fundamental (rawPredictor432 G (Uf 0) a b hδQ e)=
    actualFirstProtectedNormalizedMean432 (actualFirstProtectedJointMean432 N D
      (0,ψ (actualFirstPhysicalBasedFlatBank432 N WL 0),ψ (actualFirstPhysicalBasedFlatBank432 N WR 0))) at hg
  rw [actualOldPhysicalInsertedFieldZero432,actualFirstPhysicalBasedFlatBankZero432,actualFirstPhysicalBasedFlatBankZero432,
    hψ0] at hg
  change fundamental (rawPredictor432 G U0 a b hδQ e)=actualFirstProtectedNormalizedMean432 (actualFirstProtectedJointMean432 N D (0:E)) at hg
  rw [actualFirstProtectedJointMeanZero432 N step.hL D] at hg
  have hp:actualFirstProtectedNormalizedMean432 (1:Mat2)=1:=by
    simp [actualFirstProtectedNormalizedMean432,Matrix.trace,Fin.sum_univ_two]
  exact hg.trans hp

theorem actualFirstRawMeasuredFlatGroupValue432
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδ:0<δF)(hQ:0<δQ)(e:Link M.val)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d)
    : rawPredictor432 G U0 a b hδQ e=1:=by
  apply Subtype.ext
  apply Subtype.ext
  exact actualFirstRawMeasuredFlatValue432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
    a b hδQ hδ hQ e hMember

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawMeasuredFlatValue432
#print axioms Step17Source.Occupied.Marked.actualFirstRawMeasuredFlatGroupValue432
