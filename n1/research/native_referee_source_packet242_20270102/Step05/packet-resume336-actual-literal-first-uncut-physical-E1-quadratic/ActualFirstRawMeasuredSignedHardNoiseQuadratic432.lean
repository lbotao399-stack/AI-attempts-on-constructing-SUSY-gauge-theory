import ActualFirstRawMeasuredSignedHardMIDTangent432
import ActualFirstRawMeasuredFlatValue432
import ActualFirstCompactRelativeRadialQuadratic432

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

theorem actualFirstRawMeasuredSignedHardNoiseQuadratic432
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδ:0<δF)(hQ:0<δQ)(e:Link M.val)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d)
    (r:Site N.val→Site (N*2).val)(h:ActualOldNativeSignedPhysicalChannel432)
    (A:ActualFrameInput (N*2).val)(B:ActualFrameInput M.val):
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
    let T:=actualFirstCompactSignedInput432 h (actualFirstCompactNativeMIDScalarTangent432 N r A)
    let Q:=fun t:ℝ=>rawPredictor432 G
      (actualOldNativeSignedPhysicalField432 h (actualFirstCompactNativeMIDField432 N r A t)) a b hδQ e
    let U:=fun t:ℝ=>actualOldNativeSignedPhysicalField432 h
      (actualOldPhysicalInsertedField432 (fun _=>1) (t • B)) e
    let v:=fun c=>actualFirstCompactSignedInput432 h B (e,c)
    let w:=fun c=>actualFirstRecordRootedBondLinear432 D (fun l=>T (l,c))
    Tendsto (fun t:ℝ=>(1-(1/2:ℝ)*traceReal (fundamental (U t*(Q t)⁻¹)))/t^2) (𝓝[≠] 0)
      (𝓝 ((1/2:ℝ)*∑c:Fin 3,(v c-w c)^2)):=by
  let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
  let T:=actualFirstCompactSignedInput432 h (actualFirstCompactNativeMIDScalarTangent432 N r A)
  let Q:=fun t:ℝ=>rawPredictor432 G
    (actualOldNativeSignedPhysicalField432 h (actualFirstCompactNativeMIDField432 N r A t)) a b hδQ e
  let U:=fun t:ℝ=>actualOldNativeSignedPhysicalField432 h
    (actualOldPhysicalInsertedField432 (fun _=>1) (t • B)) e
  let v:=fun c=>actualFirstCompactSignedInput432 h B (e,c)
  let w:=fun c=>actualFirstRecordRootedBondLinear432 D (fun l=>T (l,c))
  have hM:actualFirstCompactNativeMIDField432 N r A 0=(fun _=>1):=by
    funext l
    simp [actualFirstCompactNativeMIDField432,actualFirstCompactOrderedPair432,actualOldFrameExpZero432]
  have hS:actualOldNativeSignedPhysicalField432 h (fun _:Link N.val=>(1:SU2))=(fun _=>1):=by
    funext l
    unfold actualOldNativeSignedPhysicalField432
    split_ifs <;> simp
  have hQ0:Q 0=1:=by
    dsimp only [Q]
    rw [hM,hS]
    exact actualFirstRawMeasuredFlatGroupValue432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
      a b hδQ hδ hQ e hMember
  have hQ':∀i j,HasDerivAt (fun t:ℝ=>fundamental (Q t) i j) (actualFrameLie w i j) 0:=by
    intro i j
    exact actualFirstRawMeasuredSignedHardMIDTangentDirect432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
      a b hδQ hδ hQ e hMember r h A i j
  have hUeq(t:ℝ):U t=actualFrameExpGroup (t • v):=by
    dsimp only [U,v]
    rw [actualFirstCompactSignedInsertedField432]
    change actualFrameExpGroup (fun c=>actualFirstCompactSignedInput432 h (t • B) (e,c))*1=_
    rw [mul_one]
    apply congrArg actualFrameExpGroup
    funext c
    unfold actualFirstCompactSignedInput432
    split_ifs <;> simp [Pi.smul_apply,smul_eq_mul]
  have hU0:U 0=1:=by rw [hUeq,zero_smul,actualOldFrameExpZero432]
  have hU':∀i j,HasDerivAt (fun t:ℝ=>fundamental (U t) i j) (actualFrameLie v i j) 0:=by
    intro i j
    simp_rw [hUeq,actualFrameExpGroupMatrix]
    apply actualFrameExpFirstTangent432
    · simp
    · intro c
      simpa only [Pi.smul_apply,smul_eq_mul,id_eq,one_mul] using (hasDerivAt_id (0:ℝ)).mul_const (v c)
  exact actualFirstCompactRelativeRadialQuadratic432 U Q v w hU0 hQ0 hU' hQ'

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawMeasuredSignedHardNoiseQuadratic432
