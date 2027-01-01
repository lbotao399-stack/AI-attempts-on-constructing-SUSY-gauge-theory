import B7ActualOldAuthorPhysicalGroupEquiv432
import Mathlib.MeasureTheory.Group.Measure

/-! Same-edge normalized compact Haar transport for the actual old and
actual patched author identical matrix subgroup. -/
noncomputable section
namespace B7ActualOldAuthorPhysicalGroup
open MeasureTheory

theorem author_haar_inverse :
    Measure.map groupEquiv.symm YM.CF.SU.group.probHaar =
      XuGap.ActualSU2HaarU01.haar := by
  let μ := YM.CF.SU.group.probHaar
  haveI : IsProbabilityMeasure (Measure.map groupEquiv.symm μ) :=
    Measure.isProbabilityMeasure_map continuous_groupEquiv_symm.measurable.aemeasurable
  haveI : Measure.IsMulLeftInvariant (Measure.map groupEquiv.symm μ) :=
    MeasureTheory.isMulLeftInvariant_map (μ:=μ) groupEquiv.symm.toMulHom
      continuous_groupEquiv_symm.measurable groupEquiv.symm.surjective
  exact XuGap.ActualSU2HaarU01.haar_unique _

theorem author_haar_forward :
    MeasurePreserving groupEquiv XuGap.ActualSU2HaarU01.haar
      YM.CF.SU.group.probHaar := by
  refine ⟨continuous_groupEquiv.measurable,?_⟩
  rw [←author_haar_inverse,Measure.map_map continuous_groupEquiv.measurable
    continuous_groupEquiv_symm.measurable]
  simp [Function.comp_def]

end B7ActualOldAuthorPhysicalGroup
