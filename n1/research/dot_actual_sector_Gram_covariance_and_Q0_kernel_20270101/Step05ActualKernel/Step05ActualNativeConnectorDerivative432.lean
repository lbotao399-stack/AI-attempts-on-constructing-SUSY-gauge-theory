import Step05ActualNativePredictorDerivative432
import Step05ActualNativeFlatPathDerivative432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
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

def rawTopNativeRootedReadDerivative432(v:A)(y:Site M.val)(i:I):Fin 3→ℝ:=
  deriv (fun s:ℝ=>actualOldQuaternionRead432 (rawRootedMin432 G (V (s • v)) y i)) 0

theorem rawTopNativeConnectorReadDerivative432(v:A)(a:Site M.val→TagA)(e:Link M.val)(b:TagB)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    deriv (fun s:ℝ=>actualOldQuaternionRead432 (rawConnector432 G (V (s • v)) a e b)) 0=
      rawTopNativeRootedReadDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v e.1 ((G).sampleLeft e b)+
      (fun c=>sumSigned (fun l=>v (l,c)) ((G).site e.1 ((G).sampleLeft e b)) (List.replicate step.L (.inl e.2)))-
      rawTopNativeRootedReadDerivative432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v (advance e.1 e.2) ((G).sampleRight e b):=by
  let yL:=e.1
  let yR:=advance e.1 e.2
  let xL:=(G).sampleLeft e b
  let xR:=(G).sampleRight e b
  let F:=fun s:ℝ=>rawRootedMin432 G (V (s • v)) yL xL
  let P:=fun s:ℝ=>signedTransport (V (s • v)) ((G).site yL xL) (List.replicate step.L (.inl e.2))
  let R:=fun s:ℝ=>rawRootedMin432 G (V (s • v)) yR xR
  have hs:ContDiffAt ℝ ⊤ (fun s:ℝ=>s • v) 0:=by fun_prop
  have hs0:(0:ℝ) • v=0:=zero_smul _ _
  have ht:Tendsto (fun s:ℝ=>s • v) (𝓝 0) (𝓝 0):=by simpa [hs0] using hs.continuousAt.tendsto
  have hOK:∀ y:Site M.val,rawSiteOK432 G U0 y:=fun y=>
    actualOldNativeRawFlatSiteOK432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ
  have hev:∀ᶠ t in 𝓝 (0:A),∀ y:Site M.val,rawSiteOK432 G (V t) y:=by
    apply Filter.eventually_all.2
    intro y
    have hopen:IsOpen {u:Config N.val|rawSiteOK432 G u y}:=
      actualOldNativeRawSiteOKOpen432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y
    exact (actualOldPhysicalInsertedFieldContinuous432 U0).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds (by simpa [actualOldPhysicalInsertedFieldZero432] using hOK y))
  have hF0:F 0=1:=by
    simp only [F,hs0,actualOldPhysicalInsertedFieldZero432]
    exact actualOldNativeRawRootedFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn yL hδ hsmall xL
  have hR0:R 0=1:=by
    simp only [R,hs0,actualOldPhysicalInsertedFieldZero432]
    exact actualOldNativeRawRootedFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn yR hδ hsmall xR
  have hP0:P 0=1:=by
    simp only [P,hs0,actualOldPhysicalInsertedFieldZero432,rawTopSignedTransportFlat432]
  have hF:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (F s) i j) 0:=by
    intro i j
    have hh:=actualOldNativeRawRootedPhysicalSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U0 yL
      hδ.le hsmall (hOK yL) xL i j
    rw [←hs0] at hh
    exact hh.comp (0:ℝ) hs
  have hR:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (R s) i j) 0:=by
    intro i j
    have hh:=actualOldNativeRawRootedPhysicalSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U0 yR
      hδ.le hsmall (hOK yR) xR i j
    rw [←hs0] at hh
    exact hh.comp (0:ℝ) hs
  have hP:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (P s) i j) 0:=
    rawTopNativeFlatPathSmooth432 v ((G).site yL xL) _
  have he:(fun s:ℝ=>actualOldQuaternionRead432 (rawConnector432 G (V (s • v)) a e b))=ᶠ[𝓝 0]
      (fun s=>actualOldQuaternionRead432 (F s*P s*(R s)⁻¹)):=by
    filter_upwards [ht.eventually hev] with s h
    unfold rawConnector432 rawSelectedFrame432
    simp only [if_pos (h _),F,P,R,yL,yR,xL,xR]
    rfl
  rw [he.deriv_eq,actualOldQuaternionReadDerivativeProd432 _ _ (by simp [hF0,hP0]) (by simp [hR0])
    (rawTopGroupProductEntrySmoothAt432 0 F P hF hP) (rawTopGroupInverseEntrySmoothAt432 0 R hR),
    actualOldQuaternionReadDerivativeProd432 F P hF0 hP0 hF hP,actualOldQuaternionReadDerivativeInv432 R hR0 hR]
  have hPd:=rawTopNativeFlatPathReadDerivative432 v ((G).site yL xL) (List.replicate step.L (.inl e.2))
  change deriv (fun s=>actualOldQuaternionRead432 (P s)) 0=_ at hPd
  rw [hPd]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeConnectorReadDerivative432
