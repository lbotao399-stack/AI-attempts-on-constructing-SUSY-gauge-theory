import ActualOldNativePhysicalPauliDQGauge432
import ActualOldNativeAllChannelCopiedAffineRows432
/-! Original all-H copied physical DQ row under genuine Pauli half
turn. Same chosen per-h table and exact native signed physical column;
true selected raw site/bond success and decoder membership retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
local notation "s" => actualOldNativePhysicalPauliSign432
local notation "H" => ActualOldNativeAffineChannel432
local notation "PG" => actualOldNativePhysicalPauliField432
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G[" h "]" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
local notation "Us[" V "," h "]" => actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h
include b hδQ in
theorem actualOldNativePhysicalPauliCopiedDQ432(j:Fin 3)(V:Config M.val)(h:H)
    (e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hF:δF≤actualOldNativeUniformDeltaF432)
    (hL:rawSiteOK432 G[h] Us[V,h] e.1)
    (hR:rawSiteOK432 G[h] Us[V,h] (advance e.1 e.2))
    (hBond:rawBondOK432 G[h] Us[V,h] a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d):
    actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T (PG j V) h e c q=
      s j c*s j q.2*actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q:=by
  unfold actualOldNativeAllChannelPhysicalDQ432 actualOldNativeAffineChosenBond432 actualOldNativeAffineChosenTable432
  dsimp only
  rw [actualOldNativePhysicalPauliReplica432,actualOldNativePhysicalPauliSignedField432]
  apply actualOldNativePhysicalPauliSignedColumn432
  intro p
  exact actualOldNativePhysicalPauliDQGauge432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
    a b hδQ j Us[V,h] e p c hδ hsmall hF hL hR hBond hmember
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliCopiedDQ432
