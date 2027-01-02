import ActualFirstRawMeasuredFlatInputSmooth432
import ActualFirstCompactSignedInput432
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

theorem actualFirstRawMeasuredSignedHardMIDTangent432
    (ψ:F→Z)(hψ0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hψY:∀ᶠ B in 𝓝 (actualOldBasedFlatBank432 (I:=I)),actualOldBasedFrameY432 B (ψ B)=0)
    (hUniq:∀ᶠ q in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:Z)),actualOldBasedFrameY432 q.1 q.2=0↔ψ q.1=q.2)
    (φ:S→V)(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)(rad:ℝ)
    (hUnique:∀ᶠ v in 𝓝 (0:S),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδ:0<δF)(hQ:0<δQ)(e:Link M.val)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d)
    (r:Site N.val→Site (N*2).val)(h:ActualOldNativeSignedPhysicalChannel432)
    (A:ActualFrameInput (N*2).val)(i j:Fin 2):
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
    let T:=actualFirstCompactSignedInput432 h
      (actualFirstCompactNativeMIDScalarTangent432 N r A)
    HasDerivAt (fun t:ℝ=>fundamental (rawPredictor432 G
      (actualOldNativeSignedPhysicalField432 h
        (actualFirstCompactNativeMIDField432 N r A t)) a b hδQ e) i j)
      (actualFrameLie (fun c=>actualFirstRecordRootedBondLinear432 D (fun l=>T (l,c))) i j) 0:=by
  let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
  let T:=actualFirstCompactSignedInput432 h (actualFirstCompactNativeMIDScalarTangent432 N r A)
  let q:=fun t=>actualFirstCompactSignedInput432 h (actualFirstCompactNativeMIDLogInput432 N r A t)
  let f:=fun v:A0=>fundamental (rawPredictor432 G (Uf v) a b hδQ e) i j
  have hF:ContDiffAt ℝ ⊤ f 0:=actualFirstRawMeasuredFlatInputSmooth432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
    ψ hψ0 hψ hψY hUniq φ hφ0 hφ rad hUnique a b hδQ hδ hQ e hMember i j
  have hD:HasFDerivAt f (fderiv ℝ f 0) 0:=(hF.differentiableAt (by simp)).hasFDerivAt
  have hq:HasDerivAt q T 0:=actualFirstCompactSignedInputTangent432 h _ _
    (actualFirstCompactNativeMIDLogInputTangent432 N r A)
  have hq0:q 0=0:=by
    dsimp only [q]
    rw [actualFirstCompactNativeMIDLogInputZero432,actualFirstCompactSignedInputZero432]
  have hDq:HasFDerivAt f (fderiv ℝ f 0) (q 0):=hq0 ▸ hD
  have hFq:HasDerivAt (fun t:ℝ=>f (q t)) (fderiv ℝ f 0 T) 0:=hDq.comp_hasDerivAt 0 hq
  have hline:HasDerivAt (fun t:ℝ=>t • T) T 0:=by simpa using (hasDerivAt_id (0:ℝ)).smul_const T
  have ht0:(fun t:ℝ=>t • T) 0=0:=by simp
  have hDt:HasFDerivAt f (fderiv ℝ f 0) ((fun t:ℝ=>t • T) 0):=ht0 ▸ hD
  have hFt:HasDerivAt (fun t:ℝ=>f (t • T)) (fderiv ℝ f 0 T) 0:=by
    have hh:=hDt.comp_hasDerivAt (0:ℝ) hline
    simpa only [Function.comp_def] using hh
  have hRef:=actualFirstRawMeasuredFlatDQ432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
    ψ hψ0 hψ hψY hUniq φ hφ0 hφ rad hUnique a b hδQ hδ hQ e hMember T i j
  change HasDerivAt (fun t:ℝ=>f (t • T)) (actualFrameLie (fun c=>actualFirstRecordRootedBondLinear432 D (fun l=>T (l,c))) i j) 0 at hRef
  rw [hFt.unique hRef] at hFq
  change HasDerivAt (fun t:ℝ=>fundamental (rawPredictor432 G (actualOldNativeSignedPhysicalField432 h (actualFirstCompactNativeMIDField432 N r A t)) a b hδQ e) i j) (actualFrameLie (fun c=>actualFirstRecordRootedBondLinear432 D (fun l=>T (l,c))) i j) 0
  apply hFq.congr_of_eventuallyEq
  filter_upwards [actualFirstCompactNativeMIDLogInputReentry432 N r A] with t ht
  change fundamental (rawPredictor432 G (actualOldNativeSignedPhysicalField432 h
    (actualFirstCompactNativeMIDField432 N r A t)) a b hδQ e) i j=
    fundamental (rawPredictor432 G (Uf (q t)) a b hδQ e) i j
  rw [←ht,actualFirstCompactSignedInsertedField432] <;> rfl
theorem actualFirstRawMeasuredSignedHardMIDTangentDirect432
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδ:0<δF)(hQ:0<δQ)(e:Link M.val)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d)
    (r:Site N.val→Site (N*2).val)(h:ActualOldNativeSignedPhysicalChannel432)
    (A:ActualFrameInput (N*2).val)(i j:Fin 2):
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
    let T:=actualFirstCompactSignedInput432 h
      (actualFirstCompactNativeMIDScalarTangent432 N r A)
    HasDerivAt (fun t:ℝ=>fundamental (rawPredictor432 G
      (actualOldNativeSignedPhysicalField432 h
        (actualFirstCompactNativeMIDField432 N r A t)) a b hδQ e) i j)
      (actualFrameLie (fun c=>actualFirstRecordRootedBondLinear432 D (fun l=>T (l,c))) i j) 0:=by
  have hH:IsUnit (actualOldBasedJacobian432 (actualOldBasedFlatBank432 (I:=I)) 0).det:=by
    rw [actualOldBasedFlatJacobianEqH0432]
    exact Matrix.isUnit_det_of_right_inverse frameH0RightInverse
  obtain ⟨ψ,hψ0,hψ,hψY,hUniq⟩:=actualOldNativeJointBasedFrameIFT432 _ 0 rawTopNativeBasedFlatStationary432 hH
  obtain ⟨rad,_,φ,hφ0,hφ,hUnique⟩:=rawTopNativeFixedSampleCenter432 (D:=I)
  exact actualFirstRawMeasuredSignedHardMIDTangent432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
    ψ hψ0 hψ hψY hUniq φ hφ0 hφ rad hUnique a b hδQ hδ hQ e hMember r h A i j

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawMeasuredSignedHardMIDTangent432
#print axioms Step17Source.Occupied.Marked.actualFirstRawMeasuredSignedHardMIDTangentDirect432
