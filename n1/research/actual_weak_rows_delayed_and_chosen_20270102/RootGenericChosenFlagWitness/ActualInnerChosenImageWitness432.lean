import ActualInnerChosenSeedCount432
namespace XuGap.ActualChosenSeedSector851
open ActualInnerOwnerRefinement851
noncomputable section
variable {Y F B Flag:Type}[PseudoMetricSpace Y][Fintype Y]
 [Fintype F][Fintype B][Fintype Flag][DecidableEq F][DecidableEq B][DecidableEq Flag]
theorem actualInnerChosenFlagWitness432
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (sites:actualChosenSeeds Sf Sn Bad→Finset Y)(r:ℝ)(A:ActualInnerComponent sites r)
    (x:Flag)(hx:x∈(actualInnerChosenImage432 Sf Sn Bad sites r A).toRight.toRight):
    ∃s:actualChosenSeeds Sf Sn Bad,actualInnerOwner sites r s=A ∧ s.val=Sum.inr (Sum.inr x):=by
  classical
  have hxE:(Sum.inr (Sum.inr x):F⊕(B⊕Flag))∈actualInnerChosenImage432 Sf Sn Bad sites r A:=
    Finset.mem_toRight.mp (Finset.mem_toRight.mp hx)
  unfold actualInnerChosenImage432 at hxE
  obtain ⟨s,hs,hval⟩:=Finset.mem_image.mp hxE
  exact ⟨s,(Finset.mem_filter.mp hs).2,hval⟩
end
end XuGap.ActualChosenSeedSector851
#print axioms XuGap.ActualChosenSeedSector851.actualInnerChosenFlagWitness432
