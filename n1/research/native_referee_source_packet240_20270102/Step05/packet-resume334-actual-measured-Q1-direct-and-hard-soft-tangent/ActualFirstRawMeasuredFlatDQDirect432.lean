import ActualFirstRawMeasuredFlatDQ432
import ActualOldNativeJointBasedFrameIFT432
import Step05ActualNativeFixedSampleCenter432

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

theorem actualFirstRawMeasuredFlatDQDirect432
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδ:0<δF)(hQ:0<δQ)(e:Link M.val)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d)
    (A:A0)(i j:Fin 2):
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
    HasDerivAt (fun t:ℝ=>fundamental (rawPredictor432 G (Uf (t • A)) a b hδQ e) i j)
      (actualFrameLie (fun c=>actualFirstRecordRootedBondLinear432 D (fun l=>A (l,c))) i j) 0:=by
  have hH:IsUnit (actualOldBasedJacobian432 (actualOldBasedFlatBank432 (I:=I)) 0).det:=by
    rw [actualOldBasedFlatJacobianEqH0432]
    exact Matrix.isUnit_det_of_right_inverse frameH0RightInverse
  obtain ⟨ψ,hψ0,hψ,hψY,hUniq⟩:=actualOldNativeJointBasedFrameIFT432 _ 0 rawTopNativeBasedFlatStationary432 hH
  obtain ⟨rad,_,φ,hφ0,hφ,hUnique⟩:=rawTopNativeFixedSampleCenter432 (D:=I)
  exact actualFirstRawMeasuredFlatDQ432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
    ψ hψ0 hψ hψY hUniq φ hφ0 hφ rad hUnique a b hδQ hδ hQ e hMember A i j

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawMeasuredFlatDQDirect432
