import ActualInnerChosenSeedCount432
namespace XuGap.ActualChosenSeedSector851
open ActualInnerOwnerRefinement851
noncomputable section
variable {Y F B Flag:Type}[PseudoMetricSpace Y][Fintype Y]
theorem actualInnerChosenImageDecEqCong432
    (dF dF':DecidableEq F)(dB dB':DecidableEq B)(dG:DecidableEq Flag)
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (sites:actualChosenSeeds Sf Sn Bad→Finset Y)(r:ℝ)(A:ActualInnerComponent sites r):
    @actualInnerChosenImage432 Y F B Flag _ dF dB dG Sf Sn Bad sites r A=
    @actualInnerChosenImage432 Y F B Flag _ dF' dB' dG Sf Sn Bad sites r A:=by
  have hF:dF=dF':=Subsingleton.elim _ _
  have hB:dB=dB':=Subsingleton.elim _ _
  subst dF'
  subst dB'
  rfl
end
end XuGap.ActualChosenSeedSector851
#print axioms XuGap.ActualChosenSeedSector851.actualInnerChosenImageDecEqCong432
