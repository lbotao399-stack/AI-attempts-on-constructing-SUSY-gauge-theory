import ActualIntrinsicOwnerChartJan02
import ActualOldOriginalMandatoryFrozenBorel432
import ActualOldOriginalSixRowsFieldsBorel432
import ActualIntrinsicTraceCoefficientIntegralJan02
import ActualIntrinsicLocalCoveredJan02
import ActualIntrinsicLocalOwnerScalarJan02
import ActualExplicitGaugeOwnerOptionalJan02
import ActualOldNativeRawReverseLikelihoodKeys432

/-! Actual mandatory owner roster and numerical owner value
on the canonical local raw seed completion and one actual
physical chart. Keep every physical Bad(V) globally for the
actual full Gram, but select only this intrinsic leaf's true
raw owner component sets for the original mandatory product. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualChosenSeedSector851 XuGap.ActualOutputBadMagnitudeCoverage851
open XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedComponentIntegrated851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualSixPhysicalRows851
open XuGap.ActualOldReversePhysicalOwnerGeometryValues432 XuGap.ActualPhysicalRowPriceBinding851
open XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalWindowResidual851
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualGeneratedMandatorySplit851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read I J K:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype J][Nonempty J][DecidableEq J][DecidableEq K]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "P"=>S.template
local notation "C"=>P.common
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)(cut:ℕ)(Qcopy:Config M.val)
variable (q:ActualIntrinsicSeedBitQueryJan02
  (F:=RegisteredFace N.val)(B:=RegisteredBond M.val)(Site:=NativeSite M.val))
variable (r:ℝ)(UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (raw:Finset (Link N.val))(colored:Finset (Link N.val×Fin 3))
variable (y:ℝ)(hy:0<y)
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "Cc"=>RegisteredFace M.val
local notation "Ccpl"=>RegisteredComplement M.val
local notation "H"=>ActualFirstSignedChannel432
local notation "RawSeed"=>F⊕(B⊕NativeSite M.val)
local notation "X"=>actualExplicitCopiedInputQJan02 P V v cut Qcopy actualFirstIdentityChannel432
local notation "Bad"=>actualOutputBadSites X
local notation "Seed"=>↥(actualChosenSeeds q.fineYes q.noiseYes Bad)
local notation "sites"=>generatedSeedSites X C.gaugeStep.L (id:NativeSite M.val→NativeSite M.val)
  q.fineYes q.noiseYes Bad
local notation "Tree"=>S.tree
local notation "Owner"=>originalFullSeedComponent851 sites r
local notation "A"=>actualIntrinsicTraceChartJan02 P V T v cut Qcopy q r UF dchart cfrozen χfrozen raw colored y hy
local instance : DecidableEq Owner:=Classical.decEq _

variable (ownerKeys:Finset (Finset RawSeed))
variable (KPacking:ActualExplicitOriginalPackingJan02 N K)(Klocal:Finset K)
local notation "covered"=>actualExplicitOriginalCoveredJan02 KPacking Klocal
local notation "anchorsTag"=>actualOldReverseLikelihoodAnchors432 (m:=M.val)
local notation "OG"=>explicitOwnerGeometry S V T v Qcopy cut sites r anchorsTag covered
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box0"=>(Fin 4→Fin C.gaugeStep.L)
local instance : Nonempty Box0:=⟨fun _=>⟨0,C.gaugeStep.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin C.gaugeStep.J→Box0)→TagB)
variable (δF δQ:ℝ)(hδ:δQ≤1)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
local notation "Cn"=>4*((2*(C.gaugeStep.J+3)*C.gaugeStep.L+1:ℕ):ℝ)
local notation "G"=>actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
variable (j0:ℝ)(β:ℂ)(χowner rho:ℝ→ℝ)(δ W cchart:ℝ)


open MeasureTheory XuGap.ActualSixPhysicalRows851
local notation "OV"=>actualIntrinsicCanonicalOwnerValuesJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
  raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b j0 β χowner rho δ W cchart

/-- Direct actual mandatory owner measurability from literal
physical row entry receipts and original primitive values.
The independently strict historical six raw-row theorem
is bound to this exact canonical OV, not another field or
an arbitrary whole-energy measurability assumption. -/
theorem actualIntrinsicMandatoryOwnerBorelJan02
    (hRows:∀h,ActualRowsFieldsBorel432 (fun z:A.used→ℝ=>OV.rows z h))
    (hCur:∀h a,Measurable (fun z:A.used→ℝ=>OV.cur z h a))
    (hMean:∀h a,Measurable (fun z:A.used→ℝ=>OV.mean z h a))
    (hDet:∀d,Measurable (fun z:A.used→ℝ=>OV.detLog z d))
    (hLike:∀t,Measurable (fun z:A.used→ℝ=>OV.likelihood z t))
    (hProfile:∀p,Measurable (fun z:A.used→ℝ=>OV.profile z p)):
    Measurable (actualIntrinsicMandatoryOwnerFactorJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
      raw colored y hy ownerKeys KPacking Klocal axialDecode member decode δF δQ hδ a b
      j0 β χowner rho δ W cchart):=by
  have hsg:Measurable OV.sg:=measurable_const
  have h:=actualOriginalMandatoryFrozenBorel432 OG OV β
    (fun h r=>actualRowsRawValueBorel432 (fun z:A.used→ℝ=>OV.rows z h) (hRows h) r)
    hCur hMean hDet hLike hProfile hsg
  unfold actualIntrinsicMandatoryOwnerFactorJan02
  apply Finset.measurable_fun_prod
  intro o ho
  unfold actualOldReverseSelectedOwnerFactor432
  exact (Finset.measurable_fun_prod _ (fun l _=>h.1 l)).mul
    (Finset.measurable_fun_prod _ (fun l _=>h.2 l))

end
end Step17Source.Occupied.Marked
