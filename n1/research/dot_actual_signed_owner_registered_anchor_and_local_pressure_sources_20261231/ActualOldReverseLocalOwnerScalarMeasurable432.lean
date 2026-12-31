import ActualOldReverseLocalOwnerScalarWeight432
import ActualOldOriginalMandatoryValueMeasurable432

/-! Actual Γ selected GLOBAL owner scalar Borel integration
receipt. Only the complete selected owner labels are in
the product. Genuine local ratio/base/score callback
measurable, no new measure. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedMandatorySplit851 NativeSchwartz MeasureTheory
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr γ ι:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C][DecidableEq Fr]
 [Fintype γ][Fintype ι][DecidableEq ι]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
local instance : DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (O:Finset (originalFullSeedComponent851 G.sites G.r))(β:ℂ)
variable (ratio:γ→(ι→ℝ)→ℂ)(base score:(ι→ℝ)→ℂ)
variable (hm:∀l:PhysicalMandatory (F:=F)(B:=B)(C:=C)(K0:=K)(De:=De)
  (Tag:=Tag)(Pr:=Pr) G.selected,Measurable (actualMandatoryValue G V β l))
variable (hf:∀l:Fr,Measurable (actualFrozenValue V l))
variable (hr:∀g,Measurable (ratio g))(hb:Measurable base)(hs:Measurable score)

include hm hf in
theorem actualOldReverseSelectedOwnerFactorMeasurable432
    (o:originalFullSeedComponent851 G.sites G.r):
    Measurable (actualOldReverseSelectedOwnerFactor432 G V β o):=by
  unfold actualOldReverseSelectedOwnerFactor432
  exact (Finset.measurable_prod _ (fun l _=>hm l)).mul
    (Finset.measurable_prod _ (fun l _=>hf l))

include hm hf hr hb hs in
theorem actualOldReverseLocalOwnerScalarWeightMeasurable432:
    Measurable (actualOldReverseLocalOwnerScalarWeight432 G V O β ratio base score):=by
  unfold actualOldReverseLocalOwnerScalarWeight432
  exact (((Finset.measurable_prod _ (fun o _=>actualOldReverseSelectedOwnerFactorMeasurable432
    G V β hm hf o)).mul (Finset.measurable_prod _ (fun g _=>hr g))).mul hb).mul hs

end
end XuGap.ActualGeneratedComponentIntegrated851
