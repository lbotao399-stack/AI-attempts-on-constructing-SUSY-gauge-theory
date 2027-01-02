import ActualFirstRawMeasuredSignedHardMIDTangent432
import ActualFirstCompactNativeMIDInsertion432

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

theorem actualFirstRawMeasuredLiteralSignedMIDTangent432
    (ψ:F→Z)(hψ0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hψY:∀ᶠ B in 𝓝 (actualOldBasedFlatBank432 (I:=I)),actualOldBasedFrameY432 B (ψ B)=0)
    (hUniq:∀ᶠ q in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:Z)),actualOldBasedFrameY432 q.1 q.2=0↔ψ q.1=q.2)
    (φ:S→V)(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)(rad:ℝ)
    (hUnique:∀ᶠ v in 𝓝 (0:S),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδ:0<δF)(hQ:0<δQ)(e:Link M.val)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d)
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(h:ActualOldNativeSignedPhysicalChannel432)
    (A:ActualFrameInput (N*2).val)(i j:Fin 2):
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
    let T:=actualFirstCompactSignedInput432 h
      (actualFirstCompactNativeMIDScalarTangent432 N (actualFirstCompactPhysicalHardRoot432 N cutF cutN) A)
    HasDerivAt (fun t:ℝ=>fundamental (rawPredictor432 G
      (actualOldNativeSignedPhysicalField432 h
        (actualFirstNativeMID432 N cutF cutN (actualOldPhysicalInsertedField432 (fun _=>1) (t • A)))) a b hδQ e) i j)
      (actualFrameLie (fun c=>actualFirstRecordRootedBondLinear432 D (fun l=>T (l,c))) i j) 0:=by
  simp_rw [actualFirstCompactNativeMIDInsertionSame432]
  exact actualFirstRawMeasuredSignedHardMIDTangent432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
    ψ hψ0 hψ hψY hUniq φ hφ0 hφ rad hUnique a b hδQ hδ hQ e hMember
    (actualFirstCompactPhysicalHardRoot432 N cutF cutN) h A i j

theorem actualFirstRawMeasuredLiteralSignedMIDTangentDirect432
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδ:0<δF)(hQ:0<δQ)(e:Link M.val)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d)
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(h:ActualOldNativeSignedPhysicalChannel432)
    (A:ActualFrameInput (N*2).val)(i j:Fin 2):
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
    let T:=actualFirstCompactSignedInput432 h
      (actualFirstCompactNativeMIDScalarTangent432 N (actualFirstCompactPhysicalHardRoot432 N cutF cutN) A)
    HasDerivAt (fun t:ℝ=>fundamental (rawPredictor432 G
      (actualOldNativeSignedPhysicalField432 h
        (actualFirstNativeMID432 N cutF cutN (actualOldPhysicalInsertedField432 (fun _=>1) (t • A)))) a b hδQ e) i j)
      (actualFrameLie (fun c=>actualFirstRecordRootedBondLinear432 D (fun l=>T (l,c))) i j) 0:=by
  simp_rw [actualFirstCompactNativeMIDInsertionSame432]
  exact actualFirstRawMeasuredSignedHardMIDTangentDirect432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
    a b hδQ hδ hQ e hMember (actualFirstCompactPhysicalHardRoot432 N cutF cutN) h A i j

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawMeasuredLiteralSignedMIDTangent432
#print axioms Step17Source.Occupied.Marked.actualFirstRawMeasuredLiteralSignedMIDTangentDirect432
