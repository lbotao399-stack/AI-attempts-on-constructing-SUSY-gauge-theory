import Step05ActualNativeRawConnectorFlatSmooth432

/-! Source candidate, strict native elaboration pending. Replace the flat-only
connector wrapper with the actual protected successful endpoint charts. No global
site-good assumption; the two literal endpoints suffice. -/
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

theorem actualOldNativeRawConnectorProtectedSmoothJan02(a:Site M.val→TagA)(e:Link M.val)(b:TagB)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))(i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun t:A=>fundamental (rawConnector432 G (Ut t) a e b) i j) 0:=by
  let yL:=e.1
  let yR:=advance e.1 e.2
  let xL:=(G).sampleLeft e b
  let xR:=(G).sampleRight e b
  let F:=fun t:A=>fundamental (rawRootedMin432 G (Ut t) yL xL)
  let P:=fun t:A=>actualFramePathMatrix U t ((G).site yL xL) (List.replicate (G).L (.inl e.2))
  let R:=fun t:A=>fundamental (rawRootedMin432 G (Ut t) yR xR)
  have hEv (y:Site M.val) (hy:rawSiteOK432 G U y):
      ∀ᶠ t in 𝓝 (0:A), rawSiteOK432 G (Ut t) y:=by
    have hopen:IsOpen {u:Config N.val|rawSiteOK432 G u y}:=
      actualOldNativeRawSiteOKOpen432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y
    exact (actualOldPhysicalInsertedFieldContinuous432 U).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds (by simpa [actualOldPhysicalInsertedFieldZero432] using hy))
  have hevL:=hEv e.1 hL
  have hevR:=hEv (advance e.1 e.2) hR
  have hf:∀i j,ContDiffAt ℝ ⊤ (fun t:A=>F t i j) 0:=fun i j=>
    actualOldNativeRawRootedPhysicalSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U yL
       hδ hsmall hL xL i j
  have hp:∀i j,ContDiffAt ℝ ⊤ (fun t:A=>P t i j) 0:=by
    intro i j
    have hh:ContDiff ℝ ⊤ (fun az:A×FrameVec I=>actualFramePathMatrix U az.1 ((G).site yL xL)
      (List.replicate (G).L (.inl e.2)) i j):=actualOldFramePathEntrySmooth432 U _ _ i j
    exact hh.contDiffAt.comp 0 (contDiffAt_id.prodMk (contDiffAt_const (c:=(0:FrameVec I))))
  have hr:∀i j,ContDiffAt ℝ ⊤ (fun t:A=>R t i j) 0:=fun i j=>
    actualOldNativeRawRootedPhysicalSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U yR
       hδ hsmall hR xR i j
  have hprod:∀i j,ContDiffAt ℝ ⊤ (fun t:A=>(F t*P t) i j) 0:=by
    intro i j
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum (fun k _=>(hf i k).mul (hp k j))
  have hprod2:ContDiffAt ℝ ⊤ (fun t:A=>(F t*P t*star (R t)) i j) 0:=by
    simp only [Matrix.mul_apply,Matrix.star_apply]
    exact ContDiffAt.sum (fun k _=>by
      apply ContDiffAt.mul
      · exact hprod i k
      · exact Complex.conjCLE.contDiff.contDiffAt.comp _ (hr j k))
  apply hprod2.congr_of_eventuallyEq
  filter_upwards [hevL,hevR] with t htL htR
  unfold rawConnector432 rawSelectedFrame432
  simp only [if_pos htL,if_pos htR,fund_mul,fund_inv,F,P,R,yL,yR,xL,xR]
  rw [←actualOldRawFramePathGroupAtZero432,actualOldPhysicalPathGroupInsertion432,actualFramePathGroupRead432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawConnectorProtectedSmoothJan02
