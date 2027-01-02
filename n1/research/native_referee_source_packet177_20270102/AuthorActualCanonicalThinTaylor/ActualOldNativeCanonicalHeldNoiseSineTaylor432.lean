import ActualOldNativeCanonicalHeldAnnularRemainder432
import ActualOldNativeRegisteredAnnularSignedNoisePrice432
import ActualOldNativeSignedFullDirectionalDQ432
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
local instance b1HeldEnergyN31NoiseSineTaylorV4 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1HeldEnergyM31NoiseSineTaylorV4 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1HeldEnergyMetricNoiseSine : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1HeldEnergyNENoiseSine : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance b1HeldEnergyAct31NoiseSineTaylorV4 : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _


local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen
local notation "rawL"=>actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut
local notation "rawf"=>actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut






open XuGap.ActualAnnularAffineReserve851
local notation "XM"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut
local notation "sel" h b=>actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h b



open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
open scoped ContDiff
local notation "Gh"=>fun h:H=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
local notation "Us"=>actualOldNativeAffineSignedField432 Ubar


noncomputable abbrev actualOldNativeCanonicalHeldNoiseSineTaylor432 :=
  fun (g:ℝ) z (Uheld:Config N.val) (h:H) (e:RegisteredBond M.val) (c:Fin 3)
    (E:Finset (Link N.val))
    (hsel:actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h (.inr (e,c))=true)
    (hSupp:∀q:ActualOldOrdinaryNativeCol432 N,q.1 ∉ E → rawL (h,.inr (e,c)) q=0)
    (C:ℝ) =>
    let wloc:ActualFrameInput N.val:=actualOldNativeMarkReadRestriction432 E
      (fun q:ActualOldOrdinaryNativeCol432 N=>actualHeldCoordinate Win AA g z q+af q)
    let Uloc:=actualOldPhysicalInsertedField432 Ubar wloc
    let Q0:=rawPredictor432 G Ubar a β hδQ
    let Q1:=rawPredictor432 G Uheld a β hδQ
    let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e
    fun (hQ0:actualOldNativeAffineSignedField432 Q0 h e=rawPredictor432 (Gh h) (Us h) a β hδQ e)
      (hQ1:actualOldNativeAffineSignedField432 Q1 h e=rawPredictor432 (Gh h)
        (actualOldNativeAffineSignedField432 Uloc h) a β hδQ e)
      (hTaylor:|curvature (actualOldNativeAffineSignedField432 V h e*
          (rawPredictor432 (Gh h) (actualOldNativeAffineSignedField432 Uloc h) a β hδQ e)⁻¹) c-
        curvature (actualOldNativeAffineSignedField432 V h e*
          (rawPredictor432 (Gh h) (Us h) a β hδQ e)⁻¹) c+
        ∑q:ActualOldDirectCol432 N,actualOldNativeSignedFrameInput432 Ubar h wloc q*
          actualOldDirectReferenceDQValue432 N (Us h) D c q|≤C) =>
      actualOldNativeCanonicalHeldNoiseRemainder432 (hNM:=hNM) T V axialDecode member decode
        δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen g z Uheld h e c hsel E hSupp
        (Real.sqrt step.κ*C)
        (actualOldNativeRegisteredAnnularSignedNoisePrice432 (hNM:=hNM) axialDecode member decode
          δF δQ Cn T V h a β hδQ S row v Uheld Q0 Q1 cut e c wloc hQ0 hQ1 C (by
            rw [actualOldNativeSignedDirectionalColumnSum432 Ubar h wloc] at hTaylor
            exact hTaylor))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldNoiseSineTaylor432
