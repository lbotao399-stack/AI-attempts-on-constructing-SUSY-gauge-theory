import ActualIntrinsicCurrentHardClassLiftReplayJan02
import ActualCorrectedCurrentNonratioJan02
import B7ActualOldNativeEllNumericalReadAgreement432

/-! Literal original fine-tail Mayer on the two actual class/
canonical active coordinate charts. The physical selector and
both ordered signed transport paths are evaluated on their actual
complete raw register, not a new long-path coefficient. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualGeneratedMandatorySplit851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualOldReversePhysicalOwnerGeometryValues432
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read J Seed Seed':Type}
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed][Fintype Seed']
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C"=>S.template.common
local notation "Tree"=>S.tree
variable (v:ActualPhysicalRowScalars)(cut:ℕ)
variable (sites:Seed→Finset (NativeSite M.val))(sites':Seed'→Finset (NativeSite M.val))
variable (r:ℝ)
local notation "Act"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "Act'"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites' r Tree
local notation "RR"=>ActualOldAllChannelInputRow432 N M
variable (A:ActualOrdinaryHeldPhysicalCoordinates N Act RR)
variable (A':ActualOrdinaryHeldPhysicalCoordinates N Act' RR)
local notation "H"=>ActualFirstSignedChannel432
local notation "F"=>RegisteredFace N.val
local notation "QF"=>{q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
  actualOldNativeEllTail432 cut q.1 q.2}
variable (p:H×F×QF)
variable (χ:ℝ→ℝ)(cchart:ℝ)(β:ℂ)(z:A.used→ℝ)(z':A'.used→ℝ)
local notation "R"=>((actualOldNativeEllPairRead432 v.t v.rsel p.2.1 p.2.2.val.1 p.2.2.val.2).image
  (actualOldOrdinarySignedNativeStored432 C.cutF p.1))
local notation "a"=>actualActiveLink sites C.gaugeStep.L r Tree
local notation "a'"=>actualActiveLink sites' C.gaugeStep.L r Tree

theorem actualIntrinsicFineTailClassCanonicalReplayJan02
    (j:A'.used↪A.used)
    (hloc:∀i,A.w.loc (j i).val=A'.w.loc i.val)
    (hZ:∀i,z (j i)=z' i)(hy:A.y=A'.y)
    (hA:∀e∈R,a e=a' e)
    (hColors:∀e∈R,a e=true→∀c:Fin 3,
      (e,c)∈Set.range A.w.loc↔(e,c)∈Set.range A'.w.loc)
    (hUsed:∀e∈R,a e=true→∀i:Act',(A'.w.loc i).1=e→i∈A'.used)
    (hMean:∀e∈R,a e=true→∀i:A'.used,(A'.w.loc i.val).1=e→
      A.w.mean A.rows (j i).val=A'.w.mean A'.rows i.val)
    (hraw:∀e∈R,A.rawNative z e=A'.rawNative z' e):
    actualCorrectedCurrentFineTailMayerJan02 S v cut sites r A χ cchart β R p z=
      actualCorrectedCurrentFineTailMayerJan02 S v cut sites' r A' χ cchart β R p z':=by
  have hh:=actualIntrinsicCurrentHardClassLiftReplayJan02 A A' j hloc z z' hZ hy
    a a' R hA hColors hUsed hMean χ cchart v.t
  let Ff:=restrictActualRealMomentum
    (actualEllSymbol (actualOldDiagonalHistory432 C.gaugeHs) C.row.σfine C.row.cdfine C.row.fineRoot)
  have he:actualOldNativeEllPair432 Ff (actualOldOrdinarySignedNativeField432 N C.cutF (A.rawNative z) p.1)
      v.t v.rsel p.2.1 p.2.2.val.1 p.2.2.val.2=
    actualOldNativeEllPair432 Ff (actualOldOrdinarySignedNativeField432 N C.cutF (A'.rawNative z') p.1)
      v.t v.rsel p.2.1 p.2.2.val.1 p.2.2.val.2:=by
    apply actualOldNativeEllPairReadEq432
    intro e he
    rw [actualOldNativeSignedStoredValue432,actualOldNativeSignedStoredValue432]
    rw [hraw _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)]
  unfold actualCorrectedCurrentFineTailMayerJan02
  rw [hh,he]
end
end Step17Source.Occupied.Marked
