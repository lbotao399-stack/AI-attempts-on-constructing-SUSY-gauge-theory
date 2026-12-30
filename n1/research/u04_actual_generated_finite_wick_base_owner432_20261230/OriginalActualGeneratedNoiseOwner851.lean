import OriginalActualGeneratedOwnerClosure851

/-! Physical noise H2 owner mask in the actual generated seed geometry. -/
namespace XuGap.ActualGeneratedOwnerNeighbor851
open ActualGeneratedSeedGeometry851 ActualGeneratedOwnerClosure851
 ActualChosenSeedSector851 ActualInnerOwnerRefinement851
 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualFiniteSU2OverlapU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
def generatedNoiseOwner (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (r:ℝ)(A:ActualInnerComponent (generatedSeedSites X L flag Sf Sn Bad) r):Finset B:=
  Finset.univ.filter (fun b=>actualInnerMask (generatedSeedSites X L flag Sf Sn Bad) r A (toNativeSite (X.bond b).1)=true)

end
end XuGap.ActualGeneratedOwnerNeighbor851

#print axioms XuGap.ActualGeneratedOwnerNeighbor851.generatedNoiseOwner
