import ActualOldNativeCanonicalHeldAnnularRemainder432
import ActualOldNativeAnnularRegisteredFineReadLocal432
import ActualOldNativeRegisteredAnnularThinFinePrimaryPrice432
import ActualOldNativeAnnularSignedReadRestriction432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix
open XuGap.ActualGeneratedAffineMask851
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {N M:ℕ+}
local instance b1HeldEnergyN31CanonicalHeldFinePrimaryThinTaylor : NeZero N.val:=⟨N.ne_zero⟩
local instance b1HeldEnergyM31CanonicalHeldFinePrimaryThinTaylor : NeZero M.val:=⟨M.ne_zero⟩
local instance b1HeldEnergyMetric31CanonicalHeldFinePrimaryThinTaylor : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1HeldEnergyNE31CanonicalHeldFinePrimaryThinTaylor : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps

variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "AA"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local instance b1HeldEnergyAct31CanonicalHeldFinePrimaryThinTaylor : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _


local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen
local notation "rawL"=>actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut
local notation "rawf"=>actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut






open XuGap.ActualAnnularAffineReserve851
local notation "XM"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut
local notation "sel" h b=>actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h b


theorem actualOldNativeCanonicalHeldFinePrimaryThinTaylor432RawCore
    (wloc:ActualFrameInput N.val)
    (Uheld:Config N.val)(h:H)(f:RegisteredFace N.val)(c:Fin 3)
    (E:Finset (Link N.val))
    (hIn:actualOldNativeAnnularPhysicalReadSet432 h (actualOldNativeAnnularSecondaryReadSet432 f.1 cut)⊆E):
    let Uloc:=actualOldPhysicalInsertedField432 Ubar wloc
    (∀e∈E,Uloc e=Uheld e)→
    |trueFineResidual (XM Uheld h) f 0 c-
      ((XM Ubar h).eval.fine (f,0,c)-pull (XM Ubar h).eval (.inl (f,0,c))+
        Real.sqrt row.cdfine*(∑q:ActualOldOrdinaryNativeCol432 N,wloc q*
          actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q))|≤
      Real.sqrt row.cdfine*(96*(2*‖wloc‖)^2):=by
  intro Uloc hRead
  let Q0:=rawPredictor432 G Ubar a β hδQ
  let Q1:=rawPredictor432 G Uheld a β hδQ
  let Qloc:=rawPredictor432 G Uloc a β hδQ
  have hPhysical:=actualOldNativeAnnularSignedReadEq432 Uloc Uheld h
    (actualOldNativeAnnularSecondaryReadSet432 f.1 cut) (fun e he=>hRead e (hIn he))
  have hEq:=actualOldNativeAnnularRegisteredFineReadLocal432 S step row v
    (actualOldNativeAffineSignedField432 Uloc h) (actualOldNativeAffineSignedField432 Uheld h)
    (actualOldNativeAffineSignedField432 Ubar h) (actualOldNativeAffineSignedField432 V h)
    (actualOldNativeAffineSignedField432 Qloc h) (actualOldNativeAffineSignedField432 Q1 h) cut f c hPhysical
  have hTaylor:=actualOldNativeRegisteredAnnularThinFinePrimaryPrice432 N M S step row v Ubar V Q0 Qloc cut wloc h f c
  have hEq0:trueFineResidual (XM Uloc h) f 0 c=trueFineResidual (XM Uheld h) f 0 c:=hEq.1 0
  rw [←hEq0]
  exact hTaylor

noncomputable abbrev actualOldNativeCanonicalHeldFinePrimaryThinTaylor432 :=
  fun (g:ℝ) z (Uheld:Config N.val) (h:H) (f:RegisteredFace N.val) (c:Fin 3)
    (E:Finset (Link N.val))
    (hsel:actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h (.inl (f,0,c))=true)
    (hSupp:∀q:ActualOldOrdinaryNativeCol432 N,q.1 ∉ E → rawL (h,.inl (f,0,c)) q=0)
    (hIn:actualOldNativeAnnularPhysicalReadSet432 h (actualOldNativeAnnularSecondaryReadSet432 f.1 cut)⊆E) =>
  let wloc:ActualFrameInput N.val:=actualOldNativeMarkReadRestriction432 E
    (fun q:ActualOldOrdinaryNativeCol432 N=>actualHeldCoordinate Win AA g z q+af q)
  fun hRead =>
    actualOldNativeCanonicalHeldFinePrimaryRemainder432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen g z Uheld h f c hsel E hSupp
      (Real.sqrt row.cdfine*(96*(2*‖wloc‖)^2))
      (actualOldNativeCanonicalHeldFinePrimaryThinTaylor432RawCore (hNM:=hNM) T V axialDecode member decode
        δF δQ Cn a β hδQ steps row v cut wloc Uheld h f c E hIn hRead)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldFinePrimaryThinTaylor432
