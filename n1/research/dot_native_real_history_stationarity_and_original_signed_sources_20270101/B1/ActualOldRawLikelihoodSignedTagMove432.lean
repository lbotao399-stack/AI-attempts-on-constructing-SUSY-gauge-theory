import ActualOldRawAxialEligibilitySignedMove432

/-! Actual original moving raw Q likelihood, on same true
site/bond tags and physical stored source. Complete uniform
outer tag arrays transport by site/link permutation and their
individual actual label bijections. This is not a forward
conditional probability of moving U. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G G':RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (U U':Config n)(a a':Site m→TagA)(b b':Link m→TagB)
variable (y y':Site m)(e e':Link m)(EA:TagA≃TagA)(EB:TagB≃TagB)
variable (ED:(Fin JN→Box)≃(Fin JN→Box))

theorem actualOldRawSiteLikelihoodMove432
    (hSite:rawSiteOK432 G' U' y'↔rawSiteOK432 G U y)
    (hEligible:∀k,rawSiteEligible432 G' U' y' (EA k)↔rawSiteEligible432 G U y k)
    (hTag:a' y'=EA(a y)):
    rawReverseLikelihood432 G' U' a' b' (toNativeSite y',none)=
      rawReverseLikelihood432 G U a b (toNativeSite y,none):=by
  unfold rawReverseLikelihood432 actualOldReverseLikelihoodValue432 actualOldSiteRelativeLikelihood432
  rw [actualOldLikelihoodStoredSite_fromNative432,actualOldLikelihoodStoredSite_fromNative432,hTag]
  rw [actualOldRawSiteTagWeightMove432 G G' U U' y y' EA hSite hEligible]

theorem actualOldRawBondLikelihoodMove432
    (hBond:rawBondOK432 G' U' a' e'↔rawBondOK432 G U a e)
    (hDecode:∀d,G'.decode e' (ED d)=EB(G.decode e d))
    (hTag:b' e'=EB(b e)):
    rawReverseLikelihood432 G' U' a' b' (toNativeSite e'.1,some e'.2)=
      rawReverseLikelihood432 G U a b (toNativeSite e.1,some e.2):=by
  unfold rawReverseLikelihood432 actualOldReverseLikelihoodValue432 actualOldBondRelativeLikelihood432
  rw [actualOldLikelihoodStoredSite_fromNative432,actualOldLikelihoodStoredSite_fromNative432]
  rcases e with ⟨x,i⟩
  rcases e' with ⟨x',i'⟩
  simp only [Prod.fst,Prod.snd] at hTag ⊢
  rw [hTag,actualOldRawBondTagWeightMove432 G G' U U' (x,i) (x',i') EB ED a a' hBond hDecode]

/-- Exact true array transform, once per ORIGINAL physical
site (or bond), not independently at each place its value
is read. The complete uniform finite tag law is invariant
under this literal bijective array transport. -/
def actualOldRawTagArrayEquiv432{X T:Type}(s:X≃X)(E:X→T≃T):(X→T)≃(X→T) where
  toFun q x:=E(s.symm x)(q(s.symm x))
  invFun q x:=(E x).symm (q(s x))
  left_inv q:=by funext x;simp
  right_inv q:=by funext x;simp

theorem actualOldRawTagArrayReadMove432{X T:Type}(s:X≃X)(E:X→T≃T)
    (q:X→T)(x:X):
    actualOldRawTagArrayEquiv432 s E q(s x)=E x(q x):=by
  simp [actualOldRawTagArrayEquiv432]

def actualOldRawWholeTagPairEquiv432
    (s:Site m≃Site m)(e:Link m≃Link m)
    (EA:Site m→TagA≃TagA)(EB:Link m→TagB≃TagB):
    ((Site m→TagA)×(Link m→TagB))≃((Site m→TagA)×(Link m→TagB)):=
  Equiv.prodCongr (actualOldRawTagArrayEquiv432 s EA) (actualOldRawTagArrayEquiv432 e EB)

theorem actualOldRawWholeUniformTagLawMove432
    (s:Site m≃Site m)(e:Link m≃Link m)
    (EA:Site m→TagA≃TagA)(EB:Link m→TagB≃TagB)
    (q:(Site m→TagA)×(Link m→TagB)):
    actualOldUniformReference432 _ (actualOldRawWholeTagPairEquiv432 s e EA EB q)=
      actualOldUniformReference432 _ q:=rfl

end
end XuGap.ActualOldReverseRawTaggedPredictor432
