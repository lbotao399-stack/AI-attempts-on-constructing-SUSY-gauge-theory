import ActualOldNativeRawFullBondLikelihoodReadLocal432
/-! Exact tag-read locality of the same original raw predictor/likelihood. -/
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

theorem actualOldNativeRawSelectedFrameTagLocal432
    (U:Config n)(a a':Site m→TagA)(y:Site m)(ha:a y=a' y)(i:Patch):
    rawSelectedFrame432 G U a y i=rawSelectedFrame432 G U a' y i:=by
  unfold rawSelectedFrame432
  split <;> simp [ha]

theorem actualOldNativeRawConnectorTagLocal432
    (U:Config n)(a a':Site m→TagA)(e:Link m)
    (ha:a e.1=a' e.1)(ha':a (advance e.1 e.2)=a' (advance e.1 e.2)):
    rawConnector432 G U a e=rawConnector432 G U a' e:=by
  funext j
  unfold rawConnector432
  rw [actualOldNativeRawSelectedFrameTagLocal432 G U a a' e.1 ha,
      actualOldNativeRawSelectedFrameTagLocal432 G U a a' (advance e.1 e.2) ha']

theorem actualOldNativeRawPredictorTagLocal432
    (U:Config n)(a a':Site m→TagA)(b b':Link m→TagB)(hδ:G.δQ≤1)(e:Link m)
    (ha:a e.1=a' e.1)(ha':a (advance e.1 e.2)=a' (advance e.1 e.2))(hb:b e=b' e):
    rawPredictor432 G U a b hδ e=rawPredictor432 G U a' b' hδ e:=by
  classical
  have hc:=actualOldNativeRawConnectorTagLocal432 G U a a' e ha ha'
  have hm:rawBondAverage432 G U a e=rawBondAverage432 G U a' e:=by
    unfold rawBondAverage432;rw [hc]
  have htest:rawBondOK432 G U a e↔rawBondOK432 G U a' e:=by unfold rawBondOK432;rw [hm]
  unfold rawPredictor432 rawSelectedBond432
  by_cases h:rawBondOK432 G U a e
  · simp only [dif_pos h,dif_pos (htest.mp h)]
    exact actualOldNativeRawFullNormalizeCongr432 _ _ _ _ hm
  · simp only [dif_neg h,dif_neg (fun h'=>h (htest.mpr h')),hc,hb]

theorem actualOldNativeRawBondLikelihoodTagLocal432
    (U:Config n)(a a':Site m→TagA)(b b':Link m→TagB)(e:Link m)
    (ha:a e.1=a' e.1)(ha':a (advance e.1 e.2)=a' (advance e.1 e.2))(hb:b e=b' e):
    actualOldNativeRawReverseLikelihood432 G U a b (e.1,some e.2)=
      actualOldNativeRawReverseLikelihood432 G U a' b' (e.1,some e.2):=by
  classical
  have hc:=actualOldNativeRawConnectorTagLocal432 G U a a' e ha ha'
  have ht:rawBondOK432 G U a e↔rawBondOK432 G U a' e:=by
    unfold rawBondOK432 rawBondAverage432;rw [hc]
  change actualOldNativeRawBondRelativeLikelihood432 G U a b e=
    actualOldNativeRawBondRelativeLikelihood432 G U a' b' e
  unfold actualOldNativeRawBondRelativeLikelihood432 actualOldNativeRawBondBranchWeight432
  rw [hb]
  by_cases h:rawBondOK432 G U a e
  · simp only [if_pos h,if_pos (ht.mp h)]
  · simp only [if_neg h,if_neg (fun h'=>h (ht.mpr h'))]

theorem actualOldNativeRawSiteLikelihoodTagLocal432
    (U:Config n)(a a':Site m→TagA)(b b':Link m→TagB)(y:Site m)(ha:a y=a' y):
    actualOldNativeRawReverseLikelihood432 G U a b (y,none)=
      actualOldNativeRawReverseLikelihood432 G U a' b' (y,none):=by
  change actualOldNativeRawSiteRelativeLikelihood432 G U a y=
    actualOldNativeRawSiteRelativeLikelihood432 G U a' y
  unfold actualOldNativeRawSiteRelativeLikelihood432
  rw [ha]

/-- Complete raw physical/link and tag locality simultaneously. -/
theorem actualOldNativeRawFullPredictorAndTagLocal432
    (U V:Config n)(a a':Site m→TagA)(b b':Link m→TagB)(hδ:G.δQ≤1)(e:Link m)
    (hl:∀f∈actualOldNativeRawFullBondReads432 G e,U f=V f)
    (ha:a e.1=a' e.1)(ha':a (advance e.1 e.2)=a' (advance e.1 e.2))(hb:b e=b' e):
    rawPredictor432 G U a b hδ e=rawPredictor432 G V a' b' hδ e:=
  (actualOldNativeRawFullPredictorLocal432 G U V a b hδ e hl).trans
    (actualOldNativeRawPredictorTagLocal432 G V a a' b b' hδ e ha ha' hb)

theorem actualOldNativeRawFullBondLikelihoodAndTagLocal432
    (U V:Config n)(a a':Site m→TagA)(b b':Link m→TagB)(e:Link m)
    (hl:∀f∈actualOldNativeRawFullBondReads432 G e,U f=V f)
    (ha:a e.1=a' e.1)(ha':a (advance e.1 e.2)=a' (advance e.1 e.2))(hb:b e=b' e):
    actualOldNativeRawReverseLikelihood432 G U a b (e.1,some e.2)=
      actualOldNativeRawReverseLikelihood432 G V a' b' (e.1,some e.2):=
  (actualOldNativeRawFullLikelihoodLocal432 G U V a b (e.1,some e.2) hl).trans
    (actualOldNativeRawBondLikelihoodTagLocal432 G V a a' b b' e ha ha' hb)

theorem actualOldNativeRawFullSiteLikelihoodAndTagLocal432
    (U V:Config n)(a a':Site m→TagA)(b b':Link m→TagB)(y:Site m)
    (hl:∀f∈actualOldNativeRawFullSiteReads432 G y,U f=V f)(ha:a y=a' y):
    actualOldNativeRawReverseLikelihood432 G U a b (y,none)=
      actualOldNativeRawReverseLikelihood432 G V a' b' (y,none):=
  (actualOldNativeRawFullLikelihoodLocal432 G U V a b (y,none) hl).trans
    (actualOldNativeRawSiteLikelihoodTagLocal432 G V a a' b b' y ha)

end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawPredictorTagLocal432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawBondLikelihoodTagLocal432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawSiteLikelihoodTagLocal432

#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullPredictorAndTagLocal432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullBondLikelihoodAndTagLocal432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullSiteLikelihoodAndTagLocal432
