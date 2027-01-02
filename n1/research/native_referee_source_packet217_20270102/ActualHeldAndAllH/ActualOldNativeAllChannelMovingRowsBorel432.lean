import ActualOldRegisteredPhysicalRowsMeasurable432
import ActualOldNativeRawSharedSiteGeometry432
import ActualOldNativeSignedPhysicalFieldRead432
import ActualOldBareHistoryDefinitionCore432
import OriginalActualReplicaParent851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
open MeasureTheory
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

/-- Literal old centered copied field; this distinct name avoids
redeclaring the same centeredReplica inside the independent repaired
pair Borel graph. Same crossing and physical parent formula. -/
def actualOldOrdinaryCenteredReplica432 {n m:ℕ}[NeZero n][NeZero m]
    (L:ℕ)(U:Config m):Config n:=
  fun e=>if crosses L e.1 e.2 then U (physicalParent L e.1,e.2) else 1

def actualOldNativeOrdinaryIdentityChannel432:ActualOldNativeSignedPhysicalChannel432:=
  (Equiv.refl _,fun _=>true)

theorem actualOldNativeSignedPhysicalFieldBorel432 {n:ℕ}[NeZero n]
    (h:ActualOldNativeSignedPhysicalChannel432):
    Measurable (actualOldNativeSignedPhysicalField432 (n:=n) h):=by
  apply measurable_pi_iff.mpr
  intro e
  unfold actualOldNativeSignedPhysicalField432
  split
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).inv

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualOldNativeSignedPhysicalChannel432→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T actualOldNativeOrdinaryIdentityChannel432) axialDecode member decode δF δQ Cn
local notation "Ubar" => actualOldOrdinaryCenteredReplica432 (n:=N.val) step.L V
local notation "S" => actualOldDiagonalHistory432 steps

/-- Exact original moving physical Input (10.9), same raw Q from the
identity shared table transported into every actual signed channel.
Current signed physical link map is literally historical affine map
(including the stored predecessor on a negative orientation). -/
def actualOldNativeAllChannelMovingInput432 (U:Config N.val)(h:ActualOldNativeSignedPhysicalChannel432):
    Input (n:=N.val) (m:=M.val) (F:=RegisteredFace N.val) (B:=RegisteredBond M.val)
      (C:=RegisteredFace M.val) (K:=RegisteredComplement M.val):=
  registeredOrdinaryInput S step row v
    (actualOldNativeSignedPhysicalField432 h U) (actualOldNativeSignedPhysicalField432 h Ubar)
    (actualOldNativeSignedPhysicalField432 h V)
    (actualOldNativeSignedPhysicalField432 h (rawPredictor432 G U a β hδQ)) cut

def actualOldNativeAllChannelMovingEnergy432 (U:Config N.val)(h:ActualOldNativeSignedPhysicalChannel432):
    XuGap.ActualSixPhysicalRows851.Rows (RegisteredFace N.val) (RegisteredBond M.val)
      (RegisteredFace M.val) (RegisteredComplement M.val):=
  (actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a β hδQ steps row v cut U h).eval

variable {Z:Type}[MeasurableSpace Z]
theorem actualOldNativeAllChannelMovingRowsBorel432
    (U:Z→Config N.val)(hU:Measurable U)
    (hQ:Measurable (fun U:Config N.val=>rawPredictor432 G U a β hδQ))
    (h:ActualOldNativeSignedPhysicalChannel432):
    ActualRowsFieldsBorel432 (fun z:Z=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V
      axialDecode member decode δF δQ Cn a β hδQ steps row v cut (U z) h):=by
  unfold actualOldNativeAllChannelMovingEnergy432 actualOldNativeAllChannelMovingInput432
  exact actualOldRegisteredRowsFieldsBorel432 S step row v
    (fun z=>actualOldNativeSignedPhysicalField432 h (U z)) (fun _=>actualOldNativeSignedPhysicalField432 h Ubar)
    (fun _=>actualOldNativeSignedPhysicalField432 h V)
    (fun z=>actualOldNativeSignedPhysicalField432 h (rawPredictor432 G (U z) a β hδQ)) cut
    ((actualOldNativeSignedPhysicalFieldBorel432 h).comp hU)
    measurable_const measurable_const ((actualOldNativeSignedPhysicalFieldBorel432 h).comp (hQ.comp hU))

#print axioms actualOldNativeAllChannelMovingInput432
#print axioms actualOldNativeAllChannelMovingEnergy432
#print axioms actualOldNativeAllChannelMovingRowsBorel432
end
end Step17Source.Occupied.Marked
