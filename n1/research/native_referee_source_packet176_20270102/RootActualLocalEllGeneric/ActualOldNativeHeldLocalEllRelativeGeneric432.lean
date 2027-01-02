import ActualOldNativeCanonicalHeldAffineLocalDirection432
import ActualOldNativeAnnularRegisteredFineReadLocal432
import ActualOldNativeAnnularRegisteredEllRelativeVariation432
import ActualOldNativeAnnularSignedReadRestriction432
import ActualOldNativeSignedFrameInputNormCore432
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {N M:ℕ+}
local instance rootHeldEllGenericNRelativeEll : NeZero N.val:=⟨N.ne_zero⟩
local instance rootHeldEllGenericMRelativeEll : NeZero M.val:=⟨M.ne_zero⟩
local instance rootHeldEllGenericMetricRelativeEll : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance rootHeldEllGenericNERelativeEll : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance rootHeldEllGenericActRelativeEll : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _


local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen
local notation "rawL"=>actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut
local notation "rawf"=>actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut
variable (g:ℝ)(z:ActualOldOrdinaryActiveCol432 N M step.L sites r tree→ℝ)


local notation "Xbase(" h ")"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut Ubar h
variable (wRaw:ActualFrameInput N.val)
local notation "w" => wRaw


open XuGap.ActualAnnularAffineReserve851
local notation "Xrow(" U "," h ")"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut U h
local notation "sel" h b=>actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h b



open XuGap.ActualPhysicalFlatSymbolEntry851
/-- True full simultaneous actual held ell row variation via the
same physical local inserted field. The exact signed insertion
direction has norm at most twice the local original norm; actual
complete signed read equality identifies every retained Fourier
coefficient of Uloc with the genuine held field. No independent
entry maximum times number of physical sites. -/
theorem actualOldNativeHeldLocalEllRelativeGeneric432:
    ∀(Uheld:Config N.val)(h:H)(f:RegisteredFace N.val)(c:Fin 3)
      (E:Finset (Link N.val))(η Kc:ℝ),0<η→0≤Kc→
      (∀zz a b,|actualPhysicalFourierCoefficient
        (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)) zz a b|≤
        Kc*Real.exp (-η*(actualOrdinaryEllCoverLength432 zz:ℝ)))→
      actualOldNativeAnnularPhysicalReadSet432 h (actualOldNativeAnnularSecondaryReadSet432 f.1 cut)⊆E→
      let wloc:ActualFrameInput N.val:=actualOldNativeMarkReadRestriction432 (m:=N.val) E w
      let Uloc:=actualOldPhysicalInsertedField432 Ubar wloc
      (∀e∈E,Uloc e=Uheld e)→
      let P:=Kc*(8/η)*actualOldNativeLiftGeom432 (η/2)
      ∑j:RegisteredFace N.val×Fin 3,|(Xrow(Uheld,h)).ell (f,c) j-(Xbase(h)).ell (f,c) j|≤
        (Fintype.card (HistTwo×Fin 3):ℝ)*P*(2*‖wloc‖):=by
  intro Uheld h f c E η Kc hη hKc hFour hIn wloc Uloc hRead P
  let Q0:=rawPredictor432 G Ubar a β hδQ
  let Q1:=rawPredictor432 G Uheld a β hδQ
  let Qloc:=rawPredictor432 G Uloc a β hδQ
  let wH:=actualOldNativeSignedFrameInput432 Ubar h wloc
  have hPhysical:=actualOldNativeAnnularSignedReadEq432 Uloc Uheld h
    (actualOldNativeAnnularSecondaryReadSet432 f.1 cut) (fun e he=>hRead e (hIn he))
  have hEq:=actualOldNativeAnnularRegisteredFineReadLocal432 S step row v
    (actualOldNativeAffineSignedField432 Uloc h) (actualOldNativeAffineSignedField432 Uheld h)
    (actualOldNativeAffineSignedField432 Ubar h) (actualOldNativeAffineSignedField432 V h)
    (actualOldNativeAffineSignedField432 Qloc h) (actualOldNativeAffineSignedField432 Q1 h) cut f c hPhysical
  have he(j:RegisteredFace N.val×Fin 3):(Xrow(Uloc,h)).ell (f,c) j=(Xrow(Uheld,h)).ell (f,c) j:=hEq.2 j
  simp_rw [←he]
  have hh:=actualOldNativeAnnularRegisteredEllRelativeVariation432 N M S step row v (actualOldNativeAffineSignedField432 Ubar h) wH
    (actualOldNativeAffineSignedField432 V h) (actualOldNativeAffineSignedField432 Q0 h)
    (actualOldNativeAffineSignedField432 Qloc h) cut η Kc hη hKc hFour f c
  change ∑j:RegisteredFace N.val×Fin 3,|(registeredOrdinaryInput S step row v
      (actualOldPhysicalInsertedField432 (actualOldNativeAffineSignedField432 Ubar h) wH)
      (actualOldNativeAffineSignedField432 Ubar h) (actualOldNativeAffineSignedField432 V h)
      (actualOldNativeAffineSignedField432 Qloc h) cut).ell (f,c) j-(Xbase(h)).ell (f,c) j|≤
      (Fintype.card (HistTwo×Fin 3):ℝ)*(Kc*(8/η)*‖wH‖)*actualOldNativeLiftGeom432 (η/2) at hh
  have hform:(Fintype.card (HistTwo×Fin 3):ℝ)*(Kc*(8/η)*‖wH‖)*actualOldNativeLiftGeom432 (η/2)=
      (Fintype.card (HistTwo×Fin 3):ℝ)*P*‖wH‖:=by unfold P;ring
  rw [hform] at hh
  rw [←actualOldNativeSignedInputInsertion432] at hh
  have hcoef:0≤(Fintype.card (HistTwo×Fin 3):ℝ)*P:=by
    unfold P actualOldNativeLiftGeom432
    positivity
  exact hh.trans (mul_le_mul_of_nonneg_left (actualOldNativeSignedFrameInputNorm432 Ubar h wloc) hcoef)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldLocalEllRelativeGeneric432
