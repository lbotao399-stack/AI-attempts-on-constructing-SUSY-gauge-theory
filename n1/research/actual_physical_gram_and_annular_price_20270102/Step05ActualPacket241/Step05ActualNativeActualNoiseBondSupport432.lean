import Step05ActualNativeRawPredictorMaskGerm432
import Step05ActualNativeActualNoiseBondReadLocal432
import Step05ActualNativeJointAllMask432
import Step05ActualNativeJointAllDerivativeTensor432
import Step05ActualNativeLocalOccurrencePullback432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
open Filter
set_option maxHeartbeats 600000
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(y:Site M.val)
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "X" => RawTopActualJointAllInput432 N M



local notation "S"=>RawTopNativeJointAllSlot432 N M
local instance :DecidableEq S:=Classical.decEq _
def rawTopNativeNoiseBondSupport432(e:Link M.val):Finset S:=by
  classical
  exact Finset.univ.filter (fun q:S=>match q with
    | .inl t=>t.1∈actualOldNativeRawGoodBondReads432 G e
    | .inr (.inl t)=>t.1=e.1∨t.1=advance e.1 e.2
    | .inr (.inr t)=>t.1=e)

theorem rawTopNativeNoiseBondSupportFine432(e:Link M.val)(l:Link N.val)(c:Fin 3):
    (Sum.inl (l,c):S)∈rawTopNativeNoiseBondSupport432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e↔
      l∈actualOldNativeRawGoodBondReads432 G e:=by
  classical
  simp [rawTopNativeNoiseBondSupport432]

theorem rawTopNativeNoiseBondSupportFrame432(e:Link M.val)(y:Site M.val)(c:Fin 3):
    (Sum.inr (Sum.inl (y,c)):S)∈rawTopNativeNoiseBondSupport432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e↔
      y=e.1∨y=advance e.1 e.2:=by
  classical
  simp [rawTopNativeNoiseBondSupport432]

theorem rawTopNativeNoiseBondSupportStrike432(e d:Link M.val)(c:Fin 3):
    (Sum.inr (Sum.inr (d,c)):S)∈rawTopNativeNoiseBondSupport432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e↔d=e:=by
  classical
  simp [rawTopNativeNoiseBondSupport432]

theorem rawTopNativeActualNoiseBondGoodGerm432(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (e:Link M.val)(hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ):
    ∀ᶠ p:X in 𝓝 (0:X),rawSiteOK432 G (V p.1) e.1∧rawSiteOK432 G (V p.1) (advance e.1 e.2)∧
      rawBondOK432 G (V p.1) a e:=by
  have hV:Tendsto V (𝓝 (0:A)) (𝓝 (fun _=>1)):=by
    have hh:ContinuousAt V (0:A):=(actualOldPhysicalInsertedFieldContinuous432 U0).continuousAt
    have h0:V (0:A)=(fun _=>1):=actualOldPhysicalInsertedFieldZero432 U0
    simpa only [h0] using hh.tendsto
  have hL:=hV.eventually (actualOldNativeRawSiteOKEventuallyFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e.1 hδ)
  have hR:=hV.eventually (actualOldNativeRawSiteOKEventuallyFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (advance e.1 e.2) hδ)
  have hB:=rawTopNativeRawBondOKEventuallyFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b hδ hsmall hQpos hδQ 0 0
  have ht:Tendsto (fun p:X=>p.1) (𝓝 (0:X)) (𝓝 (0:A)):=continuous_fst.continuousAt.tendsto
  exact ht.eventually (hL.and (hR.and hB))

theorem rawTopNativeActualNoiseBondMaskGerm432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (e:Link M.val)
    (hGood:∀ᶠ p:X in 𝓝 (0:X),rawSiteOK432 G (V p.1) e.1∧rawSiteOK432 G (V p.1) (advance e.1 e.2)∧
      rawBondOK432 G (V p.1) a e):
    let R:=rawTopNativeNoiseBondSupport432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e
    let P:=rawTopNativeJointAllMask432 N M R
    let f:=rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e
    f=ᶠ[𝓝 (0:X)] f∘P:=by
  intro R P f
  filter_upwards [hGood] with p hp
  have hRead:∀l∈actualOldNativeRawGoodBondReads432 G e,∀c:Fin 3,p.1 (l,c)=(P p).1 (l,c):=by
    intro l hl c
    have hh:=(rawTopNativeJointAllMaskRead432 N M R p (.inl (l,c)))
    rw [if_pos ((rawTopNativeNoiseBondSupportFine432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e l c).mpr hl)] at hh
    exact hh.symm
  have hFrame:∀y:Site M.val,y=e.1∨y=advance e.1 e.2→∀c:Fin 3,p.2.1 (y,c)=(P p).2.1 (y,c):=by
    intro y hy c
    have hh:=rawTopNativeJointAllMaskRead432 N M R p (.inr (.inl (y,c)))
    rw [if_pos ((rawTopNativeNoiseBondSupportFrame432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e y c).mpr hy)] at hh
    exact hh.symm
  have hStrike:∀c:Fin 3,p.2.2 (e,c)=(P p).2.2 (e,c):=by
    intro c
    have hh:=rawTopNativeJointAllMaskRead432 N M R p (.inr (.inr (e,c)))
    rw [if_pos ((rawTopNativeNoiseBondSupportStrike432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e e c).mpr rfl)] at hh
    exact hh.symm
  exact congrArg rawTopNativeFixedJointNoiseTrace432
    (rawTopNativeActualNoiseBondReadLocal432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e p (P p) hp hRead hFrame hStrike)

theorem rawTopNativeActualNoiseBondTensorAbsent432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (e:Link M.val)(k:ℕ)(v:Fin k→S)(j:Fin k)
    (hGood:∀ᶠ p:X in 𝓝 (0:X),rawSiteOK432 G (V p.1) e.1∧rawSiteOK432 G (V p.1) (advance e.1 e.2)∧rawBondOK432 G (V p.1) a e)
    (hf:ContDiffAt ℝ k (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) 0)
    (hAbsent:v j∉rawTopNativeNoiseBondSupport432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e):
    rawTopNativeJointAllDerivativeTensor432 N M (rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e) k v=0:=by
  let R:=rawTopNativeNoiseBondSupport432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e
  let P:=rawTopNativeJointAllMask432 N M R
  let f:=rawTopNativeFixedJointNoiseTrace432∘rawTopNativeActualNoiseBondFactors432
      (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e
  have hMask:f=ᶠ[𝓝 (0:X)] f∘P:=rawTopNativeActualNoiseBondMaskGerm432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e hGood
  have hA:P (rawTopNativeJointAllBasis432 N M (v j))=0:=rawTopNativeJointAllMaskAbsent432 N M R (v j) hAbsent
  have hZero:=rawTopNativeLocalLinearJetAbsent432 P f k hf (fun t=>rawTopNativeJointAllBasis432 N M (v t)) j hA
  unfold rawTopNativeJointAllDerivativeTensor432
  change (iteratedFDeriv ℝ k f 0 (fun t=>rawTopNativeJointAllBasis432 N M (v t)))/(k.factorial:ℝ)=0
  rw [(hMask.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds,hZero,zero_div]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseBondGoodGerm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseBondMaskGerm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNoiseBondTensorAbsent432
