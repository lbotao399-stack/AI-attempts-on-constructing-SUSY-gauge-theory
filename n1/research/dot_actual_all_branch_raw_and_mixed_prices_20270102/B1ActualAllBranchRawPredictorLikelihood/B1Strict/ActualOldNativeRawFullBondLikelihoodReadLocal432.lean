import ActualOldNativeRawFullSiteReadLocal432
import ActualOldNativeRawReverseLikelihoodKeys432
/-! Complete physical stored-link read roster for the ORIGINAL moving
raw predictor and reverse likelihood, including all successful
pair/root tests, every axial fallback tag (not just chosen), every
eligible edge and four stored plaquette factors, and all sampled
bond connectors. Finset support can deduplicate physical link reads;
the original numerical ordered path products are unchanged. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedRootedPredictor851 ActualNativeGroupedPathPrice851 ActualFrameRowMinimizer851 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851 ActualPredictorTrueMean851 ActualReplicaPlaquette851 ActualGeneratedSeedGeometry851
noncomputable section
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

/-- All physical connector reads agree, with either endpoint's actual
selected min or axial fallback. No successful branch assumption. -/
theorem actualOldNativeRawFullConnectorLocal432(U V:Config n)(a:Site m→TagA)(e:Link m)
    (hl:∀l∈actualOldNativeRawFullBondReads432 G e,U l=V l):
    rawConnector432 G U a e=rawConnector432 G V a e:=by
  have hL:∀l∈actualOldNativeRawFullSiteReads432 G e.1,U l=V l:=fun l h=>hl l
    (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hR:∀l∈actualOldNativeRawFullSiteReads432 G (advance e.1 e.2),U l=V l:=fun l h=>hl l
    (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  funext j
  unfold rawConnector432
  rw [actualOldNativeRawFullSelectedFrameLocal432 G U V a e.1 hL,
      actualOldNativeRawFullSelectedFrameLocal432 G U V a (advance e.1 e.2) hR,
      actualTransportReads U V _ _ (fun l h=>hl l (actualOldNativeRawFullLineMem432 G e j l h))]
theorem actualOldNativeRawFullAverageLocal432(U V:Config n)(a:Site m→TagA)(e:Link m)
    (hl:∀l∈actualOldNativeRawFullBondReads432 G e,U l=V l):
    rawBondAverage432 G U a e=rawBondAverage432 G V a e:=by
  unfold rawBondAverage432
  rw [actualOldNativeRawFullConnectorLocal432 G U V a e hl]
theorem actualOldNativeRawFullBondTestLocal432(U V:Config n)(a:Site m→TagA)(e:Link m)
    (hl:∀l∈actualOldNativeRawFullBondReads432 G e,U l=V l):
    rawBondOK432 G U a e↔rawBondOK432 G V a e:=by
  unfold rawBondOK432
  rw [actualOldNativeRawFullAverageLocal432 G U V a e hl]
theorem actualOldNativeRawFullNormalizeCongr432(X Y:QSpace)(hX:X≠0)(hY:Y≠0)(he:X=Y):
    normalizedGroup X hX=normalizedGroup Y hY:=by subst Y;rfl
theorem actualOldNativeRawFullPredictorLocal432(U V:Config n)(a:Site m→TagA)(b:Link m→TagB)
    (hδ:G.δQ≤1)(e:Link m)(hl:∀l∈actualOldNativeRawFullBondReads432 G e,U l=V l):
    rawPredictor432 G U a b hδ e=rawPredictor432 G V a b hδ e:=by
  classical
  have hb:=actualOldNativeRawFullBondTestLocal432 G U V a e hl
  have hm:=actualOldNativeRawFullAverageLocal432 G U V a e hl
  unfold rawPredictor432 rawSelectedBond432
  by_cases h:rawBondOK432 G U a e
  · simp only [dif_pos h,dif_pos (hb.mp h)]
    exact actualOldNativeRawFullNormalizeCongr432 _ _ _ _ hm
  · simp only [dif_neg h,dif_neg (fun hV=>h (hb.mpr hV)),actualOldNativeRawFullConnectorLocal432 G U V a e hl]

/-- All eligibility tests, including ineligible choices, determine the
same actual eligible filter and exact cardinal denominator. This is
equality of the original forward branch mass, including zeros. -/
theorem actualOldNativeRawFullSiteBranchLocal432(U V:Config n)(y:Site m)(tag:TagA)
    (hl:∀l∈actualOldNativeRawFullSiteReads432 G y,U l=V l):
    actualOldNativeRawSiteBranchWeight432 G U y tag=actualOldNativeRawSiteBranchWeight432 G V y tag:=by
  classical
  have ht:=actualOldNativeRawFullSiteTestLocal432 G U V y hl
  have he:rawSiteEligible432 G U y=rawSiteEligible432 G V y:=by
    funext a
    exact propext (actualOldNativeRawFullEligibilityLocal432 G U V y hl a)
  have hc:((Finset.univ.filter (rawSiteEligible432 G U y)).card:ℝ)=
      ((Finset.univ.filter (rawSiteEligible432 G V y)).card:ℝ):=by rw [he]
  unfold actualOldNativeRawSiteBranchWeight432
  by_cases h:rawSiteOK432 G U y
  · simp only [if_pos h,if_pos (ht.mp h)]
  · simp only [if_neg h,if_neg (fun hV=>h (ht.mpr hV)),hc]
    have hE:=actualOldNativeRawFullEligibilityLocal432 G U V y hl tag
    by_cases h:rawSiteEligible432 G U y tag
    · simp only [if_pos h,if_pos (hE.mp h)]
    · simp only [if_neg h,if_neg (fun hV=>h (hE.mpr hV))]
theorem actualOldNativeRawFullBondBranchLocal432(U V:Config n)(a:Site m→TagA)(e:Link m)(tag:TagB)
    (hl:∀l∈actualOldNativeRawFullBondReads432 G e,U l=V l):
    actualOldNativeRawBondBranchWeight432 G U a e tag=actualOldNativeRawBondBranchWeight432 G V a e tag:=by
  classical
  have ht:=actualOldNativeRawFullBondTestLocal432 G U V a e hl
  unfold actualOldNativeRawBondBranchWeight432
  by_cases h:rawBondOK432 G U a e
  · simp only [if_pos h,if_pos (ht.mp h)]
  · simp only [if_neg h,if_neg (fun hV=>h (ht.mpr hV))]
theorem actualOldNativeRawFullLikelihoodLocal432(U V:Config n)(a:Site m→TagA)(b:Link m→TagB)
    (key:Site m×Option (Fin 4))
    (hl:∀l∈actualOldNativeRawFullLikelihoodReads432 G key,U l=V l):
    actualOldNativeRawReverseLikelihood432 G U a b key=actualOldNativeRawReverseLikelihood432 G V a b key:=by
  obtain ⟨y,o⟩:=key
  cases o with
  | none=>
    unfold actualOldNativeRawReverseLikelihood432 actualOldNativeRawSiteRelativeLikelihood432
    rw [actualOldNativeRawFullSiteBranchLocal432 G U V y (a y) hl]
  | some j=>
    unfold actualOldNativeRawReverseLikelihood432 actualOldNativeRawBondRelativeLikelihood432
    change (Fintype.card TagB:ℝ)*actualOldNativeRawBondBranchWeight432 G U a (y,j) (b (y,j))=
      (Fintype.card TagB:ℝ)*actualOldNativeRawBondBranchWeight432 G V a (y,j) (b (y,j))
    rw [actualOldNativeRawFullBondBranchLocal432 G U V a (y,j) (b (y,j)) hl]
def actualOldNativeRawFullLikelihoodKeyReads432(key:ActualOldNativeReverseLikelihoodKey432 m):Finset (Link n):=
  actualOldNativeRawFullLikelihoodReads432 G (fromNativeSite key.1,key.2)
theorem actualOldNativeRawFullLikelihoodKeyLocal432(U V:Config n)(a:Site m→TagA)(b:Link m→TagB)
    (key:ActualOldNativeReverseLikelihoodKey432 m)
    (hl:∀l∈actualOldNativeRawFullLikelihoodKeyReads432 G key,U l=V l):
    actualOldNativeRawReverseLikelihoodKey432 G U a b key=actualOldNativeRawReverseLikelihoodKey432 G V a b key:=
  actualOldNativeRawFullLikelihoodLocal432 G U V a b (fromNativeSite key.1,key.2) hl
/-- Complete actual retained owner-key product, with full reads of
every key including failed and ineligible tests. No new owner map. -/
theorem actualOldNativeRawFullLikelihoodOwnerLocal432(U V:Config n)(a:Site m→TagA)(b:Link m→TagB)
    (keys:Finset (ActualOldNativeReverseLikelihoodKey432 m))
    (hl:∀l∈keys.biUnion (actualOldNativeRawFullLikelihoodKeyReads432 G),U l=V l):
    (∏key∈keys,(actualOldNativeRawReverseLikelihoodKey432 G U a b key:ℂ))=
      ∏key∈keys,(actualOldNativeRawReverseLikelihoodKey432 G V a b key:ℂ):=by
  apply Finset.prod_congr rfl
  intro key hk
  rw [actualOldNativeRawFullLikelihoodKeyLocal432 G U V a b key
    (fun l hm=>hl l (Finset.mem_biUnion.mpr ⟨key,hk,hm⟩))]

end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullConnectorLocal432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullPredictorLocal432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullSiteBranchLocal432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullLikelihoodLocal432

#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullLikelihoodKeyLocal432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullLikelihoodOwnerLocal432
