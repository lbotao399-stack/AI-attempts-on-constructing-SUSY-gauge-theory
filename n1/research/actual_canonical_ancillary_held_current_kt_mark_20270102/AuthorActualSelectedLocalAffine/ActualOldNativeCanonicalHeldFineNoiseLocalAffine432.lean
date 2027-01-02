import ActualOldNativeCanonicalHeldAffineLocalDirection432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix
open XuGap.ActualGeneratedAffineMask851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {N M:ℕ+}
local instance b1HeldEnergyN31CanonicalHeldFineNoiseLocalAffine : NeZero N.val:=⟨N.ne_zero⟩
local instance b1HeldEnergyM31CanonicalHeldFineNoiseLocalAffine : NeZero M.val:=⟨M.ne_zero⟩
local instance b1HeldEnergyMetric31CanonicalHeldFineNoiseLocalAffine : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1HeldEnergyNE31CanonicalHeldFineNoiseLocalAffine : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance b1HeldEnergyAct31CanonicalHeldFineNoiseLocalAffine : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _


local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen
local notation "rawL"=>actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut
local notation "rawf"=>actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut



local notation "X0" h=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut Ubar h


theorem actualOldNativeCanonicalHeldFinePrimaryLocalAffine432RawCore(h:H)(f:RegisteredFace N.val)(c:Fin 3)
    (wloc:ActualOldOrdinaryNativeCol432 N→ℝ):
    rawf (h,(.inl (f,0,c)))+(∑q:ActualOldOrdinaryNativeCol432 N,rawL (h,(.inl (f,0,c))) q*wloc q)=
      Real.sqrt (1/384:ℝ)*((X0 h).eval.fine (f,0,c)-pull (X0 h).eval (.inl (f,0,c))+
       Real.sqrt row.cdfine*(∑q:ActualOldOrdinaryNativeCol432 N,wloc q*
        actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q)):=by
  rw [actualOldNativeAllChannelMovingCopied432]
  simp only [actualOldNativeAllChannelRawOffset432,actualOldNativeAllChannelRawL432,if_true]
  have hs:(∑q:ActualOldOrdinaryNativeCol432 N,
      Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*
        actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q)*wloc q)=
      Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*
        (∑q:ActualOldOrdinaryNativeCol432 N,wloc q*
          actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q)):=by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hs]
  ring


noncomputable abbrev actualOldNativeCanonicalHeldFinePrimaryLocalAffine432 :=
  fun (g:ℝ) z (h:H) (f:RegisteredFace N.val) (c:Fin 3)
    (hsel:actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h (.inl (f,0,c))=true)
    (E:Finset (Link N.val))
    (hSupp:∀q:ActualOldOrdinaryNativeCol432 N,q.1 ∉ E → rawL (h,(.inl (f,0,c))) q=0) =>
  let wloc:=actualOldNativeMarkReadRestriction432 E
    (fun q:ActualOldOrdinaryNativeCol432 N=>actualHeldCoordinate Win AA g z q+af q)
  Eq.trans
    (actualOldNativeCanonicalHeldAffineLocalDirection432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen g z h (.inl (f,0,c)) hsel E hSupp)
    (actualOldNativeCanonicalHeldFinePrimaryLocalAffine432RawCore (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut h f c wloc)

theorem actualOldNativeCanonicalHeldNoiseLocalAffine432RawCore(h:H)(e:RegisteredBond M.val)(c:Fin 3)
    (wloc:ActualOldOrdinaryNativeCol432 N→ℝ):
    rawf (h,(.inr (e,c)))+(∑q:ActualOldOrdinaryNativeCol432 N,rawL (h,(.inr (e,c))) q*wloc q)=
      Real.sqrt (1/384:ℝ)*((X0 h).eval.noise (e,c)-pull (X0 h).eval (.inr (e,c))-
       Real.sqrt step.κ*(∑q:ActualOldOrdinaryNativeCol432 N,wloc q*
        actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q)):=by
  rw [actualOldNativeAllChannelMovingCopied432]
  simp only [actualOldNativeAllChannelRawOffset432,actualOldNativeAllChannelRawL432]
  have hs:(∑q:ActualOldOrdinaryNativeCol432 N,
      Real.sqrt (1/384:ℝ)*(-Real.sqrt step.κ*
        actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q)*wloc q)=
      Real.sqrt (1/384:ℝ)*(-Real.sqrt step.κ*
        (∑q:ActualOldOrdinaryNativeCol432 N,wloc q*
          actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q)):=by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hs]
  ring

noncomputable abbrev actualOldNativeCanonicalHeldNoiseLocalAffine432 :=
  fun (g:ℝ) z (h:H) (e:RegisteredBond M.val) (c:Fin 3)
    (hsel:actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h (.inr (e,c))=true)
    (E:Finset (Link N.val))
    (hSupp:∀q:ActualOldOrdinaryNativeCol432 N,q.1 ∉ E → rawL (h,(.inr (e,c))) q=0) =>
  let wloc:=actualOldNativeMarkReadRestriction432 E
    (fun q:ActualOldOrdinaryNativeCol432 N=>actualHeldCoordinate Win AA g z q+af q)
  Eq.trans
    (actualOldNativeCanonicalHeldAffineLocalDirection432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen g z h (.inr (e,c)) hsel E hSupp)
    (actualOldNativeCanonicalHeldNoiseLocalAffine432RawCore (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut h e c wloc)


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldFinePrimaryLocalAffine432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldNoiseLocalAffine432
