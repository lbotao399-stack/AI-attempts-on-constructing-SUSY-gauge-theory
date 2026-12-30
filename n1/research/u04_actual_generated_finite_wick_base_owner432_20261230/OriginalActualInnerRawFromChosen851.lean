import OriginalActualInnerChosenPhysicalCount851
import OriginalActualInnerUnionReserve851
import OriginalActualOwnerNativeAnchorAffineBind851

/-! Connect the genuine local native raw (10.11) bound on its actual
threshold helper inventory to the original chosen seed component
count. The larger helper count is used only as a positive reserve;
the actual full owner size remains the physical chosen labels. -/
namespace XuGap.ActualInnerRawFromChosen851
open ActualGeneratedSeedGeometry851 ActualGeneratedOwnerClosure851 ActualGeneratedOwnerNeighbor851
 ActualInnerOwnerRefinement851 ActualInnerChosenPhysicalCount851 ActualInnerUnionReserve851
 ActualChosenSeedSector851 ActualLocalOwnerRawSeed851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualOwnerNativeAnchorAffineBind851 ActualNativeOwnerRawReserve851 ActualOwnerEnergyBinding851
 ActualSeedOwnerCardinality851 NativeSchwartz ActualFiniteSU2OverlapU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

omit [DecidableEq B] [DecidableEq Flag] in
theorem actualFullGeneratedInnerRawReserve (L:ℕ)(flag:Flag→NativeSite m)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag)
    (r:ℝ)(hr:0≤r)(C0:originalFullSeedComponent851 (generatedSeedSites X L flag Sf Sn Bad) r)
    (coarse:C→NativeSite m)(compl:K→NativeSite m)(c δ W:ℝ)(hc:0≤c)
    (hf:∀p∈Sf,δ*X.t≤chord (X.fineGroup p))(hn:∀b∈Sn,W*X.t≤chord (X.noiseGroup b))
    (hLocal:∀ A∈actualInnerOwnersOfFull (generatedSeedSites X L flag Sf Sn Bad) r C0,
      let own:=actualInnerMask (generatedSeedSites X L flag Sf Sn Bad) r A
      let Q:=componentPhysicalSeeds X L flag Sf Sn Bad r A
      c*X.t^2*(actualN X (generatedFineOwner X L flag Sf Sn Bad r A)
        (generatedNoiseOwner X L flag Sf Sn Bad r A) Q.toRight.toRight δ W:ℝ)≤
      rawOwner X (generatedFineOwner X L flag Sf Sn Bad r A)
        (generatedNoiseOwner X L flag Sf Sn Bad r A) (rawOwned own coarse) (rawOwned own compl)):
    c*X.t^2*(nativeOwnerCount (generatedSeedSites X L flag Sf Sn Bad) r C0:ℝ)≤
      rawOwnedEnergy (actualInnerUnionMask (generatedSeedSites X L flag Sf Sn Bad) r C0)
        (fun p=>nativeCenteredParent (m:=m) L (X.fx p)) (fun b=>toNativeSite (X.bond b).1) coarse compl X.eval:=by
  apply actualFullInnerRawReserve _ r hr C0 _ _ coarse compl X.eval c X.t
  intro A hA
  have hcount:=actualComponentChosenCountNativeSuperset X L flag Sf Sn Bad r hr A δ W hf hn
  have hc' :(c*X.t^2)*((actualInnerSeeds (generatedSeedSites X L flag Sf Sn Bad) r A).card:ℝ)≤
      c*X.t^2*(actualN X (generatedFineOwner X L flag Sf Sn Bad r A)
        (generatedNoiseOwner X L flag Sf Sn Bad r A)
        (componentPhysicalSeeds X L flag Sf Sn Bad r A).toRight.toRight δ W:ℝ):=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (mul_nonneg hc (sq_nonneg _))
  refine hc'.trans ?_
  rw [actualRawOwnedNative]
  exact hLocal A hA

end
end XuGap.ActualInnerRawFromChosen851
#print axioms XuGap.ActualInnerRawFromChosen851.actualFullGeneratedInnerRawReserve
