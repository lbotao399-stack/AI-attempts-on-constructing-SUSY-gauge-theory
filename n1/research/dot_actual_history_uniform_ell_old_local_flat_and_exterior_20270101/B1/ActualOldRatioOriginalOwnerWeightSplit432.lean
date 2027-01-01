import ActualOldReverseLocalOwnerScalarWeight432

/-! Literal original selected local owner scalar Weight split
for finite complete ratio regroup. Omitting the ratio product
is exact multiplication, never division by a ratio factor
(which may vanish). All actual mandatory/frozen owners,
nonratio optional base and derivative score stay inside the
common observer. True prior per-provenance rare factors stay
in F, not here. Source only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 NativeSchwartz
  ActualSelectedEnergyRoster851 ActualSeedOwnerCardinality851
  ActualInnerUnionReserve851 MeasureTheory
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
variable (O:Finset (originalFullSeedComponent851 G.sites G.r))

def actualOldRatioOmittedOwnerWeight432(β:ℂ)
    (base score:(ι→ℝ)→ℂ)(z:ι→ℝ):ℂ:=
  (∏owner∈O,actualOldReverseSelectedOwnerFactor432 G V β owner z)*base z*score z

theorem actualOldRatioOriginalOwnerWeightSplit432(β:ℂ)
    (ratio:γ→(ι→ℝ)→ℂ)(base score:(ι→ℝ)→ℂ)(z:ι→ℝ):
    actualOldReverseLocalOwnerScalarWeight432 G V O β ratio base score z=
      actualOldRatioOmittedOwnerWeight432 G V O β base score z*(∏g,ratio g z):=by
  unfold actualOldReverseLocalOwnerScalarWeight432 actualOldRatioOmittedOwnerWeight432
  ring

theorem actualOldRatioOriginalWholeObserverSplit432(β:ℂ)
    (ratio:γ→(ι→ℝ)→ℂ)(base score Read:(ι→ℝ)→ℂ)(z:ι→ℝ):
    Read z*actualOldReverseLocalOwnerScalarWeight432 G V O β ratio base score z=
      (Read z*actualOldRatioOmittedOwnerWeight432 G V O β base score z)*(∏g,ratio g z):=by
  rw [actualOldRatioOriginalOwnerWeightSplit432]
  ring

end
end XuGap.ActualGeneratedComponentIntegrated851
