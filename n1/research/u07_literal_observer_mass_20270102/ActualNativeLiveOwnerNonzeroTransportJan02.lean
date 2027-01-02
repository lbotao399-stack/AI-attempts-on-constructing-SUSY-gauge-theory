import OriginalActualGeneratedOwnerModulus851
import ActualOldNativeInstalledOwnerLikelihood432

/-! Exact nonzero-domain seam of the actual current original
generated owner and the tracked canonical native held-owner.
This does not identify their nonzero numerical weights.
Source-only, original coimport pending. -/
namespace U07ActualNativeOwnerNumerics
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualCompulsoryScalarProduct851
  XuGap.ActualSelectedEnergyRoster851 XuGap.ActualGeneratedMandatorySplit851
  XuGap.ActualInnerUnionReserve851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualOwnerEnergyBinding851
noncomputable section
open scoped BigOperators
variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]

theorem actualGeneratedOwnerNonzeroIffJan02
    (sites:Seed→Finset Y)(r:ℝ)(o:originalFullSeedComponent851 sites r)
    (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)(affine:H→A→Y)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (frozen:Finset Fr)(fsite:Fr→Y)(sg:ℂ)
    (anchorsDe:De→Finset Y)(anchorsTag:Tag→Finset Y)(anchorsPr:Pr→Finset Y)
    (kindPr:Pr→OriginalShortMandatoryKind851)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ):
    actualGeneratedOwnerProduct sites r o fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile≠0 ↔
    ((∏ _l∈generatedFrozenRows sites r o frozen fsite,sg⁻¹)≠0) ∧
    ((∏ l∈generatedProfileRows sites r o kindPr anchorsPr,profile l)≠0) ∧
    ((∏ l∈generatedLikelihoodRows sites r o anchorsTag,(likelihood l:ℂ))≠0):=by
  classical
  rw [actualGeneratedOwnerProductExact]
  unfold compulsorySc
  have hd : (∏ d∈generatedDetRows sites r o anchorsDe,Complex.exp (detLog d))≠0:=
    Finset.prod_ne_zero_iff.mpr fun d _=>Complex.exp_ne_zero _
  have he : (∏ l∈ownerRows (nativeFullH200Mask sites r o) (energyAnchor fine noise coarse compl affine),
        Complex.exp (-β*(energyValue D w selected cur mean l:ℂ)))≠0:=
    Finset.prod_ne_zero_iff.mpr fun l _=>Complex.exp_ne_zero _
  simp only [mul_ne_zero_iff,hd,he,and_true,true_and]
  tauto

/-- Only the actual support factors govern nonzero admission.
Same frozen/profile/tag roster and values are required; all
energy and determinant differences are immaterial ONLY for
this boolean domain, not the numerical product or its bound. -/
theorem actualNativeLiveOwnerNonzeroTransportJan02
    (sites:Seed→Finset Y)(r:ℝ)(o:originalFullSeedComponent851 sites r)
    (fine fine':H→F→Y)(noise noise':H→B→Y)(coarse coarse':H→C→Y)
    (compl compl':H→K→Y)(affine affine':H→A→Y)
    (D D':H→Rows F B C K)(w w':H→ℝ)(selected selected':H→A→Bool)
    (cur mean cur' mean':H→A→ℝ)(β β':ℂ)
    (frozen:Finset Fr)(fsite:Fr→Y)(sg:ℂ)
    (anchorsDe anchorsDe':De→Finset Y)(anchorsTag:Tag→Finset Y)(anchorsPr:Pr→Finset Y)
    (kindPr:Pr→OriginalShortMandatoryKind851)
    (detLog detLog':De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ):
    actualGeneratedOwnerProduct sites r o fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile≠0 ↔
    actualOldNativeInstalledOwnerFactor432 sites r o fine' noise' coarse' compl' affine' D' w'
      selected' cur' mean' β' frozen fsite sg anchorsDe' anchorsTag anchorsPr kindPr detLog'
      likelihood profile≠0:=by
  change actualGeneratedOwnerProduct sites r o fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile≠0 ↔
    actualGeneratedOwnerProduct sites r o fine' noise' coarse' compl' affine' D' w'
      selected' cur' mean' β' frozen fsite sg anchorsDe' anchorsTag anchorsPr kindPr detLog'
      likelihood profile≠0
  rw [actualGeneratedOwnerNonzeroIffJan02,actualGeneratedOwnerNonzeroIffJan02]

end
end U07ActualNativeOwnerNumerics
