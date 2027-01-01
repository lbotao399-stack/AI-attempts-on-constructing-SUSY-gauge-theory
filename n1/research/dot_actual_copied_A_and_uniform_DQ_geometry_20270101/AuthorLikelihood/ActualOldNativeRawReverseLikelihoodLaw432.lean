import ActualOldNativeRawReverseLikelihoodKeys432

/-! Fixed physical U only: genuine site conditional and exact
box push bond normalization, and actual reverse owner product
complex-factor support. Reverse moving-U outer measure unchanged. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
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

theorem actualOldNativeRawSiteBranchWeightNonneg432(y:Site m)(tag:TagA):
    0≤actualOldNativeRawSiteBranchWeight432 G U y tag:=by
  classical
  unfold actualOldNativeRawSiteBranchWeight432
  split
  · exact actualOldUniformReferenceNonneg432 _ _
  · split <;> positivity

theorem actualOldNativeRawSiteBranchWeightUnit432(y:Site m)
    (hne:¬rawSiteOK432 G U y→∃tag,rawSiteEligible432 G U y tag):
    ∑tag:TagA,actualOldNativeRawSiteBranchWeight432 G U y tag=1:=by
  classical
  by_cases hok:rawSiteOK432 G U y
  · simpa [actualOldNativeRawSiteBranchWeight432,hok] using actualOldUniformReferenceUnit432 TagA
  · obtain ⟨tag,ht⟩:=hne hok
    have hc:0<(Finset.univ.filter (rawSiteEligible432 G U y)).card:=by
      exact Finset.card_pos.mpr ⟨tag,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
    simp only [actualOldNativeRawSiteBranchWeight432,if_neg hok]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc.ne')]

theorem actualOldNativeRawBondBranchWeightNonneg432(e:Link m)(tag:TagB):
    0≤actualOldNativeRawBondBranchWeight432 G U a e tag:=by
  classical
  unfold actualOldNativeRawBondBranchWeight432
  split
  · exact actualOldUniformReferenceNonneg432 _ _
  · exact rawBondWeightNonneg432 _ _ _

theorem actualOldNativeRawBondBranchWeightUnit432(e:Link m):
    ∑tag:TagB,actualOldNativeRawBondBranchWeight432 G U a e tag=1:=by
  classical
  by_cases hok:rawBondOK432 G U a e
  · simpa [actualOldNativeRawBondBranchWeight432,hok] using actualOldUniformReferenceUnit432 TagB
  · simpa [actualOldNativeRawBondBranchWeight432,hok] using rawBondWeightUnit432 G e

theorem actualOldNativeRawLikelihoodKeyComplexProductEligible432
    (keys:Finset (ActualOldNativeReverseLikelihoodKey432 m))
    (hN:(∏l∈keys,(actualOldNativeRawReverseLikelihoodKey432 G U a b l:ℂ))≠0)
    (y:Site m)(hy:(toNativeSite y,none)∈keys)(hFail:¬rawSiteOK432 G U y):
    rawSiteEligible432 G U y (a y):=by
  apply actualOldNativeRawSiteLikelihoodNonzeroEligible432 G U a b y _ hFail
  intro hz
  apply hN
  apply Finset.prod_eq_zero hy
  rw [actualOldNativeRawReverseLikelihoodKeyRead432,hz,Complex.ofReal_zero]

theorem actualOldNativeRawLikelihoodKeyFullComplexProductEligible432
    (hN:(∏l:ActualOldNativeReverseLikelihoodKey432 m,(actualOldNativeRawReverseLikelihoodKey432 G U a b l:ℂ))≠0)
    (y:Site m)(hFail:¬rawSiteOK432 G U y):
    rawSiteEligible432 G U y (a y):=
  actualOldNativeRawLikelihoodKeyComplexProductEligible432 G U a b Finset.univ hN y (Finset.mem_univ _) hFail

end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawSiteBranchWeightNonneg432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawSiteBranchWeightUnit432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawBondBranchWeightNonneg432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawBondBranchWeightUnit432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawLikelihoodKeyComplexProductEligible432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawLikelihoodKeyFullComplexProductEligible432
