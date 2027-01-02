import ActualNativePaperSelectedGramSeamJan02
import ActualExplicitGaugeChartWithCopyQJan02
import ActualOldNativeAllChannelCanonicalSelectedRows432

/-! Direct current Aσ row seam on literal shared selected T0.
Source-only until all original imports and this module are replayed.
The full selected L uses no copied-Q normalizer receipt. Offsets
use only true local physical selected stored bond equality;
the existing total Qcopy is never redefined on rough links. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Key I J:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualFirstSignedChannel432
local notation "idH"=>actualFirstIdentityChannel432
variable (P:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)
local notation "C"=>P.common
local notation "Tree"=>actualOldOrdinaryForestTreeMask432 C.forest
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (Tn:H→ActualFirstSharedProtectedSiteTable432 N M C.gaugeStep.L C.gaugeStep.J (I:=I))
variable (hTable:∀h:H,T.sites h=actualOldNativeAffineChosenTable432 (hNM:=C.hNM) Tn V h)
variable (hCopy:actualOldOrdinaryCopiedField432 N C.gaugeStep.L V=centeredReplica (n:=N.val) C.gaugeStep.L V)
variable (tag:Site M.val→FrameOrder)(hTree:Tree=actualOldNativeRawLocalTreeMask432 C.gaugeStep.L C.gaugeStep.hL C.hNM tag)

variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin C.gaugeStep.L):=⟨fun _=>⟨0,C.gaugeStep.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin C.gaugeStep.J→Fin 4→Fin C.gaugeStep.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "Ubar"=>centeredReplica (n:=N.val) C.gaugeStep.L V
local notation "G0"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=C.hNM) (Tn idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G0 Ubar a b hδQ
variable (v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "NativeInput"=>actualOldNativeAllChannelCopiedInput432 (hNM:=C.hNM) Tn V axialDecode member decode δF δQ Cn a b hδQ C.gaugeHs C.row v V cut
local notation "NativeL"=>actualOldNativeAllChannelRawL432 (hNM:=C.hNM) Tn V axialDecode member decode δF δQ Cn a b hδQ C.gaugeHs C.row v V cut
local notation "NativeOffset"=>actualOldNativeAllChannelRawOffset432 (hNM:=C.hNM) Tn V axialDecode member decode δF δQ Cn a b hδQ C.gaugeHs C.row v V cut

theorem actualNativePaperCopiedInputAtActualQJan02(h:H):
    actualExplicitCopiedInputQJan02 P V v cut Qbar h=NativeInput h:=by
  unfold actualExplicitCopiedInputQJan02 actualOldNativeAllChannelCopiedInput432
  rw [actualNativePaperCopiedSignedJan02 C.cutF V hCopy h,
    actualNativePaperSignedFieldJan02 C.cutC h V,
    actualNativePaperSignedFieldJan02 C.cutC h Qbar]

theorem actualNativePaperRawLAtActualQJan02 (rr:ActualOldAllChannelInputRow432 N M)
    (q:Link N.val×Fin 3):
    actualExplicitRawLQJan02 P V T v cut Qbar rr q=NativeL rr q:=by
  unfold actualExplicitRawLQJan02 actualOldNativeAllChannelRawL432
  rw [actualNativePaperCopiedInputAtActualQJan02 P V Tn hCopy axialDecode member decode δF δQ Cn a b hδQ v cut]
  rcases rr with ⟨h,rr⟩
  rcases rr with f|e
  · rcases f with ⟨p,i,c⟩
    simp_rw [actualNativePaperPhysicalDFJan02 C.cutF V hCopy]
  · rcases e with ⟨p,c⟩
    simp_rw [actualNativePaperPhysicalDQJan02 C.cutF V T Tn hTable hCopy]

theorem actualNativePaperRawLAtAnyQJan02 (Qcopy:Config M.val)(rr:ActualOldAllChannelInputRow432 N M)
    (q:Link N.val×Fin 3):
    actualExplicitRawLQJan02 P V T v cut Qcopy rr q=NativeL rr q:=by
  rw [actualExplicitRawLQ_independentJan02 P V T v cut Qcopy Qbar]
  exact actualNativePaperRawLAtActualQJan02 P V T Tn hTable hCopy axialDecode member decode δF δQ Cn a b hδQ v cut rr q

theorem actualNativePaperRawOffsetAtActualQJan02 (rr:ActualOldAllChannelInputRow432 N M):
    actualExplicitRawOffsetQJan02 P V v cut Qbar rr=NativeOffset rr:=by
  unfold actualExplicitRawOffsetQJan02 actualOldNativeAllChannelRawOffset432
  rw [actualNativePaperCopiedInputAtActualQJan02 P V Tn hCopy axialDecode member decode δF δQ Cn a b hδQ v cut]

variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sf"=>actualOldOrdinarySelectFine432 (step:=C.gaugeStep)(cutF:=C.cutF) sites r Tree cut
local notation "sb"=>actualOldOrdinarySelectNoise432 T sites r Tree
local notation "sfn"=>actualOldNativeAffineSelectFine432 (step:=C.gaugeStep) sites r Tree cut
local notation "sbn"=>actualOldNativeAffineSelectNoise432 (hNM:=C.hNM) Tn V sites r Tree
local notation "AF"=>actualOldOrdinaryFrozenVec432 N M C.gaugeStep.L sites r Tree
    (actualOldRawFrozenLogVec432 (actualOldOrdinaryCopiedField432 N C.gaugeStep.L V) UF dchart cfrozen v.t χfrozen)
local notation "AFn"=>actualOldNativeCanonicalFrozenVec432 C.gaugeStep.L sites r Tree V UF dchart cfrozen v.t χfrozen
local notation "PaperRows"=>fun Qcopy=>actualExplicitSelectedRowsQJan02 P V T v cut sites r UF dchart cfrozen χfrozen Qcopy
local notation "NativeRows"=>actualOldNativeAllChannelSelectedAffineRows432 (hNM:=C.hNM) Tn V axialDecode member decode δF δQ Cn a b hδQ C.gaugeHs C.row v V cut sfn sbn AFn
local notation "NativeCanonical"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=C.hNM) Tn V axialDecode member decode δF δQ Cn a b hδQ C.gaugeHs C.row v cut sites r tag UF dchart cfrozen χfrozen

theorem actualNativePaperFrozenVecJan02(q:Link N.val×Fin 3):AF q=AFn q:=by
  unfold actualOldOrdinaryFrozenVec432 actualOldNativeCanonicalFrozenVec432
  rw [hCopy] <;> rfl

theorem actualNativePaperSelectJan02(rr:ActualOldAllChannelInputRow432 N M):
    (match rr.2 with | .inl (p,_,_)=>sf rr.1 p | .inr (e,_)=>sb rr.1 e)=
      (match rr.2 with | .inl (p,_,_)=>sfn rr.1 p | .inr (e,_)=>sbn rr.1 e):=by
  rcases rr with ⟨h,rr⟩
  rcases rr with f|e
  · rcases f with ⟨p,i,c⟩
    exact actualNativePaperSelectFineJan02 (step:=C.gaugeStep) C.cutF sites r Tree cut h p
  · rcases e with ⟨p,c⟩
    exact actualNativePaperSelectNoiseJan02 C.cutF V T Tn hTable sites r Tree h p

theorem actualNativePaperSelectedLJan02(Qcopy:Config M.val)
    (rr:ActualOldAllChannelInputRow432 N M)(q:Link N.val×Fin 3):
    (PaperRows Qcopy).L rr q=NativeRows.L rr q:=by
  unfold actualExplicitSelectedRowsQJan02 actualOldNativeAllChannelSelectedAffineRows432
  rw [actualNativePaperSelectJan02 P V T Tn hTable cut sites r]
  rw [actualNativePaperRawLAtAnyQJan02 P V T Tn hTable hCopy axialDecode member decode δF δQ Cn a b hδQ v cut Qcopy rr q]

-- This is precisely the genuine local selected physical Qcopy receipt,
-- on the unchanged original total Qcopy. The equality is only for
-- actual selected signed noise stored representatives.
theorem actualNativePaperSelectedSignedQJan02(Qcopy:Config M.val)
    (hQ:∀h:H,∀e:RegisteredBond M.val,sb h e=true→
      Qcopy (actualOldNativeAffineSignedStored432 h e)=Qbar (actualOldNativeAffineSignedStored432 h e))
    (h:H)(e:RegisteredBond M.val)(hs:sb h e=true):
    actualOldOrdinarySignedNativeField432 M C.cutC Qcopy h e=
      actualOldOrdinarySignedNativeField432 M C.cutC Qbar h e:=by
  rw [actualNativePaperSignedFieldJan02,actualNativePaperSignedFieldJan02]
  unfold actualOldNativeAffineSignedField432
  rw [hQ h e hs]

theorem actualNativePaperSelectedOffsetJan02(Qcopy:Config M.val)
    (hQ:∀h:H,∀e:RegisteredBond M.val,sb h e=true→
      Qcopy (actualOldNativeAffineSignedStored432 h e)=Qbar (actualOldNativeAffineSignedStored432 h e))
    (rr:ActualOldAllChannelInputRow432 N M):
    (PaperRows Qcopy).f rr=NativeRows.f rr:=by
  rw [actualExplicitSelectedOffsetQ_localJan02 P V T v cut sites r UF dchart cfrozen χfrozen Qcopy Qbar
    (actualNativePaperSelectedSignedQJan02 P V T Tn axialDecode member decode δF δQ Cn a b hδQ sites r Qcopy hQ)]
  unfold actualExplicitSelectedRowsQJan02 actualOldNativeAllChannelSelectedAffineRows432
  rw [actualNativePaperSelectJan02 P V T Tn hTable cut sites r]
  rw [actualNativePaperRawOffsetAtActualQJan02 P V Tn hCopy axialDecode member decode δF δQ Cn a b hδQ v cut rr]
  simp_rw [actualNativePaperRawLAtAnyQJan02 P V T Tn hTable hCopy axialDecode member decode δF δQ Cn a b hδQ v cut Qbar,
    actualNativePaperFrozenVecJan02 P V hCopy v sites r UF dchart cfrozen χfrozen]

theorem actualNativePaperCanonicalLJan02(Qcopy:Config M.val)
    (rr:ActualOldAllChannelInputRow432 N M)(q:Link N.val×Fin 3):
    (PaperRows Qcopy).L rr q=NativeCanonical.L rr q:=by
  rw [actualNativePaperSelectedLJan02 P V T Tn hTable hCopy axialDecode member decode δF δQ Cn a b hδQ v cut sites r UF dchart cfrozen χfrozen Qcopy rr q]
  unfold actualOldNativeAllChannelCanonicalSelectedRows432
  rw [hTree]

theorem actualNativePaperCanonicalOffsetJan02(Qcopy:Config M.val)
    (hQ:∀h:H,∀e:RegisteredBond M.val,sb h e=true→
      Qcopy (actualOldNativeAffineSignedStored432 h e)=Qbar (actualOldNativeAffineSignedStored432 h e))
    (rr:ActualOldAllChannelInputRow432 N M):
    (PaperRows Qcopy).f rr=NativeCanonical.f rr:=by
  rw [actualNativePaperSelectedOffsetJan02 P V T Tn hTable hCopy axialDecode member decode δF δQ Cn a b hδQ v cut sites r UF dchart cfrozen χfrozen Qcopy hQ rr]
  unfold actualOldNativeAllChannelCanonicalSelectedRows432
  rw [hTree]

/-- The original normalized predictor matrix, read on one actual
physical stored representative whose true copied weak branch
has been verified. No global nonzero normalizer is needed. -/
theorem actualNativePaperQcopyAtProtectedReferenceJan02(Qcopy:Config M.val)
    (e:Link M.val)(hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hLeft:rawSiteOK432 G0 Ubar e.1)
    (hRight:rawSiteOK432 G0 Ubar (advance e.1 e.2))
    (hBond:rawBondOK432 G0 Ubar a e)
    (hMem:∀d:ActualFirstVariableOffsetChoice C.gaugeStep.L C.gaugeStep.J,
      member e (decode e d)=(Tn idH).member d)
    (hReference:fundamental (Qcopy e)=T.predictorMatrix idH e):
    Qcopy e=Qbar e:=by
  let q:Link N.val×Fin 3:=((fineCenter C.gaugeStep.L C.gaugeStep.hL C.hNM e.1,0),0)
  have hSame:=actualOldNativeSameBorelSelectedDQReentry432 (hNM:=C.hNM) (Tn idH)
    axialDecode member decode δF δQ Cn Ubar q a b hδQ e hδ hsmall hLeft hRight hBond hMem
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (Qcopy e)=fundamental (Qbar e)
  rw [hReference]
  have hMatrix:T.predictorMatrix idH e=
      actualOldDirectReferencePredictorMatrix432 N Ubar
        (actualFirstSharedSiteBondRecord432 N M C.gaugeStep.L C.gaugeStep.J
          (actualOldNativeSameBorelSharedTable432 (hNM:=C.hNM) (Tn idH) Ubar)
          C.gaugeStep.hL C.hNM e):=by
    unfold ActualOldOrdinarySharedReferenceTable432.predictorMatrix
    rw [actualNativePaperCopiedSignedJan02 C.cutF V hCopy,
      actualNativePaperActualBondJan02 C.cutF V T Tn hTable]
    unfold actualOldNativeAffineChosenBond432 actualOldNativeAffineChosenTable432
    rw [actualOldNativeAffineSignedFieldIdentity432]
  rw [hMatrix]
  exact hSame.1.symm

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePaperCopiedInputAtActualQJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperRawLAtActualQJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperRawLAtAnyQJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperRawOffsetAtActualQJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperFrozenVecJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperSelectJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperSelectedLJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperSelectedSignedQJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperSelectedOffsetJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperCanonicalLJan02
#print axioms Step17Source.Occupied.Marked.actualNativePaperCanonicalOffsetJan02

#print axioms Step17Source.Occupied.Marked.actualNativePaperQcopyAtProtectedReferenceJan02
