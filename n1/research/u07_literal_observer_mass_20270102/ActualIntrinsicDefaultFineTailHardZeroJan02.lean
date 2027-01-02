import ActualIntrinsicOptionalHardZeroJan02
import ActualCorrectedCurrentNonratioJan02

/-! Original actual selected default and fineTail role
nonzero guards. Broad displacement-only default is
deliberately excluded. The receiver keeps every original
selected ticket value (including some 0). Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualGeneratedMandatorySplit851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualOldReversePhysicalOwnerGeometryValues432
  XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
variable {N M : ℕ+} {Read J I Seed : Type}
  [Fintype I] [Nonempty I] [DecidableEq I]
  [Fintype J] [Nonempty J] [DecidableEq J] [Fintype Seed]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val) := nativeCoarseMetric M.val
variable (S : ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C" => S.template.common
local notation "Tree" => S.tree
variable (V : Config M.val)
variable (T : ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v : ActualPhysicalRowScalars) (Qcopy : Config M.val)
variable (cut : ℕ) (sites : Seed → Finset (NativeSite M.val)) (r : ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "RR" => ActualOldAllChannelInputRow432 N M
variable (A : ActualOrdinaryHeldPhysicalCoordinates N Act RR)
local notation "Used" => A.used
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "Cc" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "Pr" => ActualOldOwnerProfileKey432 F B N.val
local notation "active" => actualActiveLink sites C.gaugeStep.L r Tree
variable (anchorsTag : ActualOldReverseLikelihoodKey432 M.val → Finset (NativeSite M.val))
variable (covered : Site N.val → Bool)
local notation "OG" => explicitOwnerGeometry S V T v Qcopy cut sites r anchorsTag covered
variable (OV : ActualOwnerValues (Z:=Used→ℝ)(F:=F)(B:=B)(C:=Cc)(K:=K)
  (A:=InputRow F B)(H:=H)(De:=Link N.val)(Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=Pr))
variable (χ : ℝ → ℝ) (cchart : ℝ) (β : ℂ)

/-- Literal non-broad selected original default with zero
hard product is zero, not absent. Broad default is smooth
displacement-only and must not be declared hard by this. -/
theorem actualCorrectedDefaultHardZeroJan02
    (raw:Pr→Finset (Link N.val))(q:actualOldOptionalDefaultRoster432 OG)(z:Used→ℝ)
    (hb:actualOldOptionalDefaultIsBroad432 (N:=N)(M:=M) q.val=false)
    (hz:actualCorrectedHardReadProfileJan02 A χ cchart v.t active (raw q.val) z=0):
    actualCorrectedCurrentDefaultMayerJan02 S V T v Qcopy cut sites r A
      anchorsTag covered OV χ cchart raw q z=0:=by
  unfold actualCorrectedCurrentDefaultMayerJan02 actualOldOptionalDefaultValue432
  simp [hb,hz]

local notation "QF"=>{q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
  actualOldNativeEllTail432 cut q.1 q.2}

/-- Actual fine-tail Mayer is literally zero when its complete
physical hard test product is zero. Coarse tail is a smooth
held V source and is not included. -/
theorem actualCorrectedFineTailHardZeroJan02
    (raw:Finset (Link N.val))(q:H×F×QF)(z:Used→ℝ)
    (hz:actualCorrectedHardReadProfileJan02 A χ cchart v.t active raw z=0):
    actualCorrectedCurrentFineTailMayerJan02 S v cut sites r A χ cchart β raw q z=0:=by
  unfold actualCorrectedCurrentFineTailMayerJan02
  rw [if_pos hz]

end
end Step17Source.Occupied.Marked
