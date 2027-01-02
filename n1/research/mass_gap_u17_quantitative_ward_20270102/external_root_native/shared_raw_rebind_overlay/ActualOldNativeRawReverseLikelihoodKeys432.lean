import ActualOldNativeRawReverseLikelihood432
import OriginalActualReplicaPlaquette851

/-! Staging import rebind: use the exact existing original
physical fromNativeSite/siteCoordInjective declarations,
not another extracted full replica module. Numerical bodies
below unchanged. Reentry to the original native periodic site/bond key roster
for actual relative likelihood; physical decoded site is the same
stored point, not an independent tag coordinate. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (U:Config n)(a:Site m→TagA)(b:Link m→TagB)

theorem actualOldNativeLikelihoodPhysicalSiteFromNative432(y:Site m):
    fromNativeSite (toNativeSite y)=y:=by
  apply siteCoordInjective
  intro j
  rw [fromNativeSiteCoord]
  simp [toNativeSite]

abbrev ActualOldNativeReverseLikelihoodKey432(m:ℕ):Type:=NativeSite m×Option (Fin 4)
def actualOldNativeRawReverseLikelihoodKey432(l:ActualOldNativeReverseLikelihoodKey432 m):ℝ:=
  actualOldNativeRawReverseLikelihood432 G U a b (fromNativeSite l.1,l.2)

theorem actualOldNativeRawReverseLikelihoodKeyRead432(y:Site m)(i:Option (Fin 4)):
    actualOldNativeRawReverseLikelihoodKey432 G U a b (toNativeSite y,i)=
      actualOldNativeRawReverseLikelihood432 G U a b (y,i):=by
  unfold actualOldNativeRawReverseLikelihoodKey432
  rw [actualOldNativeLikelihoodPhysicalSiteFromNative432]

theorem actualOldNativeRawLikelihoodKeyProductEligible432
    (keys:Finset (ActualOldNativeReverseLikelihoodKey432 m))
    (hN:(∏l∈keys,actualOldNativeRawReverseLikelihoodKey432 G U a b l)≠0)
    (y:Site m)(hy:(toNativeSite y,none)∈keys)(hFail:¬rawSiteOK432 G U y):
    rawSiteEligible432 G U y (a y):=by
  apply actualOldNativeRawSiteLikelihoodNonzeroEligible432 G U a b y _ hFail
  intro hz
  apply hN
  apply Finset.prod_eq_zero hy
  rw [actualOldNativeRawReverseLikelihoodKeyRead432,hz]

theorem actualOldNativeRawLikelihoodKeyFullProductEligible432
    (hN:(∏l:ActualOldNativeReverseLikelihoodKey432 m,actualOldNativeRawReverseLikelihoodKey432 G U a b l)≠0)
    (y:Site m)(hFail:¬rawSiteOK432 G U y):
    rawSiteEligible432 G U y (a y):=
  actualOldNativeRawLikelihoodKeyProductEligible432 G U a b Finset.univ hN y (Finset.mem_univ _) hFail

end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawReverseLikelihoodKeyRead432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawLikelihoodKeyProductEligible432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawLikelihoodKeyFullProductEligible432
