import ActualOldNativePhysicalInputInsertionContinuous432
import ActualOldNativeRawSameLawBorelFrameDirect432
/-! The actual historical successful raw site event remains open
along a genuine physical one-parameter inserted fine gauge field.
No measurable/continuous compact minimizer selection is assumed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851
open Filter
open scoped Topology
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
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

theorem actualOldNativeRawSiteOKEventuallyInserted432(U:Config N.val)(b:ActualFrameInput N.val)
    (y:Site M.val)(hOK:rawSiteOK432 G U y):
    ∀ᶠ t in nhds (0:ℝ),rawSiteOK432 G (actualOldPhysicalInsertedField432 U (t • b)) y:=by
  let f:=fun t:ℝ=>actualOldPhysicalInsertedField432 U (t • b)
  have hfc:Continuous f:=actualOldPhysicalInsertedCurveContinuous432 U b
  have h0:f 0=U:=by simp [f,actualOldPhysicalInsertedFieldZero432]
  have hopen:IsOpen {U:Config N.val|rawSiteOK432 G U y}:=
    actualOldNativeRawSiteOKOpen432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y
  have hh:{U':Config N.val|rawSiteOK432 G U' y}∈nhds (f 0):=
    hopen.mem_nhds (by simpa [h0] using hOK)
  exact hfc.continuousAt.preimage_mem_nhds hh

theorem actualOldNativeRawAllSitesEventuallyInserted432(U:Config N.val)(b:ActualFrameInput N.val)
    (hOK:∀y:Site M.val,rawSiteOK432 G U y):
    ∀ᶠ t in nhds (0:ℝ),∀y:Site M.val,rawSiteOK432 G (actualOldPhysicalInsertedField432 U (t • b)) y:=by
  rw [Filter.eventually_all]
  exact fun y=>actualOldNativeRawSiteOKEventuallyInserted432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U b y (hOK y)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSiteOKEventuallyInserted432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawAllSitesEventuallyInserted432
