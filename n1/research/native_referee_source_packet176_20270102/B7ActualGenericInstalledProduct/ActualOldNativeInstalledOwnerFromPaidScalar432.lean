import ActualOldNativeInstalledOwnerLikelihood432
import OriginalActualGeneratedOwnerModulus851
namespace Step17Source.Occupied.Marked
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualGeneratedMandatorySplit851 XuGap.ActualSelectedEnergyRoster851
  XuGap.ActualSeedOwnerCardinality851 XuGap.ActualCompulsoryScalarProduct851
  XuGap.ActualOwnerEnergyExponential851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]

/-- Original installed generated product consumes the actual paid scalar
roster and the same live original owner energy. This is a lightweight
rebind of the existing original generated-product equality, to avoid
repeated elaboration of the large canonical chart. -/
theorem actualOldNativeInstalledOwnerFromPaidScalar432
    (sites:Seed→Finset Y)(r:ℝ)(o:originalFullSeedComponent851 sites r)
    (fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)(compl:H→K→Y)(affine:H→A→Y)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (frozen:Finset Fr)(fsite:Fr→Y)(sg:ℂ)
    (anchorsDe:De→Finset Y)(anchorsTag:Tag→Finset Y)(anchorsPr:Pr→Finset Y)(kindPr:Pr→OriginalShortMandatoryKind851)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ)(c t:ℝ)
    (hβ:0≤β.re)
    (hEnergy:c*t^2*(nativeOwnerCount sites r o:ℝ)≤
      ownerEnergy (nativeFullH200Mask sites r o) (energyAnchor fine noise coarse compl affine) D w selected cur mean)
    (hSc:‖compulsorySc (generatedFrozenRows sites r o frozen fsite) (generatedDetRows sites r o anchorsDe)
      (generatedProfileRows sites r o kindPr anchorsPr) sg detLog profile *
      (∏ l∈generatedLikelihoodRows sites r o anchorsTag,(likelihood l:ℂ))‖≤
        Real.exp (β.re*c*t^2*(nativeOwnerCount sites r o:ℝ)/2)):
    ‖actualOldNativeInstalledOwnerFactor432 sites r o fine noise coarse compl affine D w selected cur mean β
      frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile‖≤
      Real.exp (-β.re*c*t^2*(nativeOwnerCount sites r o:ℝ)/2):=by
  change ‖actualGeneratedOwnerProduct sites r o fine noise coarse compl affine D w selected cur mean β
    frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile‖≤_
  rw [actualGeneratedOwnerProductExact]
  refine (ownerProductSc (nativeFullH200Mask sites r o) (energyAnchor fine noise coarse compl affine)
    D w selected cur mean β _ (β.re*c*t^2*(nativeOwnerCount sites r o:ℝ)/2)
    (c*t^2*(nativeOwnerCount sites r o:ℝ)) hβ hSc hEnergy).trans ?_
  apply Real.exp_le_exp.mpr
  ring_nf
  exact le_rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInstalledOwnerFromPaidScalar432
