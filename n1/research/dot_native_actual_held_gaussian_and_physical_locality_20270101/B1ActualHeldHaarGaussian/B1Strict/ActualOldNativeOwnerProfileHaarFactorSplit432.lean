import ActualOldNativeInstalledOwnerProfile432
/-! The original owner profile contains exactly one true normalized
Pauli Haar ratio at each active physical link. Separate it from the
pre-Haar profile bank (which retains rho and all other actual
profiles) to prevent double-counting upon applying the Haar chart. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {F B C K:Type}[DecidableEq F][DecidableEq B][Fintype F][Fintype B]
variable {n m:ℕ}[NeZero n][NeZero m]
def actualOldNativeOwnerPreHaarProfileValue432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)(covered bad:Site n→Bool)
    (active:Link n→Bool)(rlink:Link n→ℝ):ActualOldNativeOwnerProfileKey432 F B n→ℂ
  | .inr (.inr (.inr (.inr e)))=>if active e then rho (rlink e) else 1
  | key=>actualOldNativeOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink key
def actualOldNativeOwnerHaarRatioFactor432
    (active:Link n→Bool)(rlink:Link n→ℝ):ActualOldNativeOwnerProfileKey432 F B n→ℂ
  | .inr (.inr (.inr (.inr e)))=>if active e then actualOldNativeOwnerHaarSincRatio432 (rlink e) else 1
  | _=>1
theorem actualOldNativeOwnerProfileHaarFactorSplit432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)(covered bad:Site n→Bool)
    (active:Link n→Bool)(rlink:Link n→ℝ)(key:ActualOldNativeOwnerProfileKey432 F B n):
    actualOldNativeOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink key=
      actualOldNativeOwnerPreHaarProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink key*
        actualOldNativeOwnerHaarRatioFactor432 active rlink key:=by
  rcases key with p|key
  · simp [actualOldNativeOwnerPreHaarProfileValue432,actualOldNativeOwnerHaarRatioFactor432]
  rcases key with b|key
  · simp [actualOldNativeOwnerPreHaarProfileValue432,actualOldNativeOwnerHaarRatioFactor432]
  rcases key with x|key
  · simp [actualOldNativeOwnerPreHaarProfileValue432,actualOldNativeOwnerHaarRatioFactor432]
  rcases key with e|e
  · simp [actualOldNativeOwnerPreHaarProfileValue432,actualOldNativeOwnerHaarRatioFactor432]
  · cases h:active e <;> simp [actualOldNativeOwnerProfileValue432,actualOldNativeOwnerPreHaarProfileValue432,actualOldNativeOwnerHaarRatioFactor432,h]
theorem actualOldNativeOwnerHaarRatioFullProduct432(active:Link n→Bool)(rlink:Link n→ℝ):
    (∏key:ActualOldNativeOwnerProfileKey432 F B n,actualOldNativeOwnerHaarRatioFactor432 active rlink key)=
      ∏e:Link n,if active e then (actualOldNativeOwnerHaarSincRatio432 (rlink e):ℂ) else 1:=by
  simp [ActualOldNativeOwnerProfileKey432,Fintype.prod_sum_type,actualOldNativeOwnerHaarRatioFactor432]
theorem actualOldNativeOwnerProfileFullHaarFactorSplit432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)(covered bad:Site n→Bool)
    (active:Link n→Bool)(rlink:Link n→ℝ):
    (∏key:ActualOldNativeOwnerProfileKey432 F B n,
       actualOldNativeOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink key)=
    (∏key:ActualOldNativeOwnerProfileKey432 F B n,
       actualOldNativeOwnerPreHaarProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink key)*
    (∏e:Link n,if active e then (actualOldNativeOwnerHaarSincRatio432 (rlink e):ℂ) else 1):=by
  simp_rw [actualOldNativeOwnerProfileHaarFactorSplit432]
  rw [Finset.prod_mul_distrib,actualOldNativeOwnerHaarRatioFullProduct432]
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeOwnerProfileHaarFactorSplit432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeOwnerProfileFullHaarFactorSplit432
