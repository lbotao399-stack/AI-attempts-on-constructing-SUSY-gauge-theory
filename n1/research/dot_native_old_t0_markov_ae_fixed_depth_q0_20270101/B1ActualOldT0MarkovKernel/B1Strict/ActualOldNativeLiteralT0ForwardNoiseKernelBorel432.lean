import ActualOldNativeForwardNoiseConditionalBorelGeneric432
import ActualOldNativeLiteralT0ForwardNoiseKernelUnit432
import ActualOldNativeRawPredictorUniformBorel432
import ActualOldNativeRawReverseLikelihoodBorel432
/-! Literal original T0 actual Borel shared tags and same actual raw
predictor populate the exact jointly Borel physical conditional density.
No independent law or branch selector. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFrameCompletedProjector851
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000
variable {N M:ℕ+}
local instance b1FixedQFwdBorelN1:NeZero N.val:=⟨N.ne_zero⟩
local instance b1FixedQFwdBorelM1:NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance b1FixedQFwdBorelNonemptyB1:Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance b1FixedQFwdBorelNonemptyDraw1:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩

theorem actualOldNativeLiteralT0JointWeightBorel432
    (δF δQ Cn:ℝ)(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))
    (a:Site M.val→ActualOldNativeT0AxialTag432 step.L step.J)
    (b:Link M.val→ActualOldNativeT0BondTag432 step.L step.J)
    (hF:0≤δF)(hFs:δF≤actualOldNativeUniformDeltaF432):
    Measurable (fun U:Config N.val=>actualOldNativeRawJointTagWeight432
      (actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn) U a b):=by
  classical
  let T:=actualOldNativeLiteralT0432 step.L step.J hNM order zz
  let ax:=fun (_:Site M.val) (a:ActualOldNativeT0AxialTag432 step.L step.J)=>a
  let mem:=fun (_:Link M.val) (b:ActualOldNativeT0BondTag432 step.L step.J)=>b.val
  let dec:=fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J
  unfold actualOldNativeRawJointTagWeight432
  apply Measurable.mul
  · exact Finset.measurable_prod _ (fun y _=>actualOldNativeRawSiteBranchWeightBorel432 (hNM:=hNM)
      T ax mem dec δF δQ Cn y (a y))
  · exact Finset.measurable_prod _ (fun e _=>actualOldNativeRawBondBranchWeightBorel432 (hNM:=hNM)
      T ax mem dec δF δQ Cn a e (b e) hF hFs)

theorem actualOldNativeLiteralT0ForwardNoiseKernelBorel432
    (δF δQ Cn:ℝ)(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))(hδQ:δQ≤1)(β:ℝ)
    (hF:0≤δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432):
    Measurable (fun UV:Config N.val×Config M.val=>
      actualOldNativeLiteralT0ForwardNoiseKernel432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β UV.1 UV.2):=by
  let T:=actualOldNativeLiteralT0432 step.L step.J hNM order zz
  let ax:=fun (_:Site M.val) (a:ActualOldNativeT0AxialTag432 step.L step.J)=>a
  let mem:=fun (_:Link M.val) (b:ActualOldNativeT0BondTag432 step.L step.J)=>b.val
  let dec:=fun (_:Link M.val)=>actualOldNativeT0BondDecode432 step.L step.J
  unfold actualOldNativeLiteralT0ForwardNoiseKernel432
  apply actualOldNativeForwardNoiseConditionalBorel432
  · exact fun a b=>actualOldNativeLiteralT0JointWeightBorel432 (step:=step) (hNM:=hNM) δF δQ Cn order zz a b hF hFs
  · exact fun a b=>actualOldNativeRawPredictorUniformBorel432 (hNM:=hNM) T ax mem dec δF δQ Cn a b hδQ hF hFs

theorem actualOldNativeLiteralT0ForwardNoiseProbability432
    (δF δQ Cn:ℝ)(order:Site M.val→FrameOrder)
    (zz:Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))(hδQ:δQ≤1)(β:ℝ)(U:Config N.val)
    (hCn:4*(actualOldNativeT0Side432 step.L step.J:ℝ)≤Cn):
    IsProbabilityMeasure ((linkMeasure M.val).withDensity (fun V=>ENNReal.ofReal
      (actualOldNativeLiteralT0ForwardNoiseKernel432 (step:=step) (hNM:=hNM) δF δQ Cn order zz hδQ β U V))) :=
  actualOldNativeForwardNoiseConditionalProbability432
    (actualOldNativeLiteralT0RawGeometry432 (step:=step) (hNM:=hNM) order zz δF δQ Cn)
    hδQ β step.κ U
    (actualOldNativeLiteralT0JointTagUnit432 (step:=step) (hNM:=hNM) δF δQ Cn order zz U hCn)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0JointWeightBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0ForwardNoiseKernelBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0ForwardNoiseProbability432
