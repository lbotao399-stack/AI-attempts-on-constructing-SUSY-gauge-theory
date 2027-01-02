import ActualIntrinsicCurrentHardClassLiftReplayJan02
import ActualCorrectedCurrentNonratioJan02
import ActualCrossOwnerLocalProfileReplayJan02

/-! Direct original default Mayer on actual class and canonical
local owner geometries. Both physical labels are the same
original raw/default slot. The actual profile and original
hard-argument equality are the proven local physical entries.
Broad chart bypasses the hard product in both sources. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualOldReversePhysicalOwnerGeometryValues432
  XuGap.ActualGeneratedMandatorySplit851
noncomputable section
variable {N M:ℕ+}{Read J I Seed Seed':Type}
  [Fintype I][Nonempty I][DecidableEq I][Fintype J][Nonempty J][DecidableEq J]
  [Fintype Seed][Fintype Seed']
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C"=>S.template.common
local notation "Tree"=>S.tree
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)(Qcopy:Config M.val)(cut:ℕ)
variable (sites:Seed→Finset (NativeSite M.val))(sites':Seed'→Finset (NativeSite M.val))(r:ℝ)
local notation "Act"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "Act'"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites' r Tree
local notation "RR"=>ActualOldAllChannelInputRow432 N M
variable (A:ActualOrdinaryHeldPhysicalCoordinates N Act RR)
variable (A':ActualOrdinaryHeldPhysicalCoordinates N Act' RR)
local notation "H"=>ActualFirstSignedChannel432
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "Cc"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
local notation "Pr"=>ActualOldOwnerProfileKey432 F B N.val
variable (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
variable (covered covered':Site N.val→Bool)
local notation "OG"=>explicitOwnerGeometry S V T v Qcopy cut sites r anchorsTag covered
local notation "OG'"=>explicitOwnerGeometry S V T v Qcopy cut sites' r anchorsTag covered'
variable (OV:ActualOwnerValues (Z:=A.used→ℝ)(F:=F)(B:=B)(C:=Cc)(K:=K)
  (A:=InputRow F B)(H:=H)(De:=Link N.val)(Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=Pr))
variable (OV':ActualOwnerValues (Z:=A'.used→ℝ)(F:=F)(B:=B)(C:=Cc)(K:=K)
  (A:=InputRow F B)(H:=H)(De:=Link N.val)(Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=Pr))
variable (q:actualOldOptionalDefaultRoster432 OG)(q':actualOldOptionalDefaultRoster432 OG')
variable (rawHard:Pr→Finset (Link N.val))(χ:ℝ→ℝ)(cchart:ℝ)
variable (z:A.used→ℝ)(z':A'.used→ℝ)
local notation "a"=>actualActiveLink sites C.gaugeStep.L r Tree
local notation "a'"=>actualActiveLink sites' C.gaugeStep.L r Tree

theorem actualIntrinsicDefaultClassCanonicalReplayJan02
    (hQ:q.val=q'.val)
    (j:A'.used↪A.used)
    (hloc:∀i,A.w.loc (j i).val=A'.w.loc i.val)
    (hZ:∀i,z (j i)=z' i)(hy:A.y=A'.y)
    (hA:∀e∈rawHard q.val,a e=a' e)
    (hColors:∀e∈rawHard q.val,a e=true→∀c:Fin 3,
      (e,c)∈Set.range A.w.loc↔(e,c)∈Set.range A'.w.loc)
    (hUsed:∀e∈rawHard q.val,a e=true→∀i:Act',(A'.w.loc i).1=e→i∈A'.used)
    (hMean:∀e∈rawHard q.val,a e=true→∀i:A'.used,(A'.w.loc i.val).1=e→
      A.w.mean A.rows (j i).val=A'.w.mean A'.rows i.val)
    (hprofile:OV.profile z q.val=OV'.profile z' q'.val):
    actualCorrectedCurrentDefaultMayerJan02 S V T v Qcopy cut sites r A
      anchorsTag covered OV χ cchart rawHard q z=
    actualCorrectedCurrentDefaultMayerJan02 S V T v Qcopy cut sites' r A'
      anchorsTag covered' OV' χ cchart rawHard q' z':=by
  have hh:=actualIntrinsicCurrentHardClassLiftReplayJan02 A A' j hloc z z' hZ hy
    a a' (rawHard q.val) hA hColors hUsed hMean χ cchart v.t
  unfold actualCorrectedCurrentDefaultMayerJan02 actualOldOptionalDefaultValue432
  rw [←hQ,hh] 
  rw [←hQ] at hprofile
  rw [hprofile]
end
end Step17Source.Occupied.Marked
