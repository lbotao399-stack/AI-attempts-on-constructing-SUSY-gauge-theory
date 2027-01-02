import ActualOldNativeRawFullBondLikelihoodReadLocal432

/-! Continue the original strict all-branch raw stored-link locality
to different outside tag completions. Actual selected site tags and
actual two site endpoint/bond tags agree; no equality of unrelated
global tag fields or independent new reference draws. Source candidate. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualGeneratedSeedGeometry851 ActualReplicaPlaquette851
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]
variable {Patch Order TagA TagB Box Edge Face : Type}
 [Fintype Patch] [Fintype Order] [Nonempty Order] [Fintype TagA] [Nonempty TagA]
 [Fintype TagB] [Nonempty TagB] [Fintype Box] [Nonempty Box] [Fintype Edge] [Fintype Face]
variable {JN : ℕ}
variable (G : RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (U V : Config n) (a a' : Site m → TagA) (b b' : Link m → TagB)

theorem actualEmittedRawSelectedFrameTagLocalJan02(y : Site m)
    (ha : a y = a' y) :
    rawSelectedFrame432 G U a y = rawSelectedFrame432 G U a' y := by
  classical
  funext i
  simp only [rawSelectedFrame432,ha]

theorem actualEmittedRawConnectorTagLocalJan02(e : Link m)
    (hl : a e.1 = a' e.1) (hr : a (advance e.1 e.2) = a' (advance e.1 e.2)) :
    rawConnector432 G U a e = rawConnector432 G U a' e := by
  funext t
  unfold rawConnector432
  rw [actualEmittedRawSelectedFrameTagLocalJan02 G U a a' e.1 hl,
    actualEmittedRawSelectedFrameTagLocalJan02 G U a a' (advance e.1 e.2) hr]

theorem actualEmittedRawAverageTagLocalJan02(e : Link m)
    (hl : a e.1 = a' e.1) (hr : a (advance e.1 e.2) = a' (advance e.1 e.2)) :
    rawBondAverage432 G U a e = rawBondAverage432 G U a' e := by
  unfold rawBondAverage432
  rw [actualEmittedRawConnectorTagLocalJan02 G U a a' e hl hr]

theorem actualEmittedRawPredictorTagLocalJan02(hδ : G.δQ ≤ 1)(e : Link m)
    (hl : a e.1 = a' e.1) (hr : a (advance e.1 e.2) = a' (advance e.1 e.2))
    (hb : b e = b' e) :
    rawPredictor432 G U a b hδ e = rawPredictor432 G U a' b' hδ e := by
  classical
  have havg:=actualEmittedRawAverageTagLocalJan02 G U a a' e hl hr
  have hOK:rawBondOK432 G U a e↔rawBondOK432 G U a' e:=by
    unfold rawBondOK432
    rw [havg]
  unfold rawPredictor432 rawSelectedBond432
  by_cases h:rawBondOK432 G U a e
  · simp only [dif_pos h,dif_pos (hOK.mp h)]
    exact actualOldNativeRawFullNormalizeCongr432 _ _ _ _ havg
  · simp only [dif_neg h,dif_neg (fun h' => h (hOK.mpr h')),
      actualEmittedRawConnectorTagLocalJan02 G U a a' e hl hr,hb]

theorem actualEmittedRawPredictorPhysicalTagLocalJan02(hδ : G.δQ ≤ 1)(e : Link m)
    (hread : ∀ l ∈ actualOldNativeRawFullBondReads432 G e,U l=V l)
    (hl : a e.1 = a' e.1) (hr : a (advance e.1 e.2) = a' (advance e.1 e.2))
    (hb : b e = b' e) :
    rawPredictor432 G U a b hδ e = rawPredictor432 G V a' b' hδ e :=
  (actualOldNativeRawFullPredictorLocal432 G U V a b hδ e hread).trans
    (actualEmittedRawPredictorTagLocalJan02 G V a a' b b' hδ e hl hr hb)

theorem actualEmittedRawSiteLikelihoodTagLocalJan02(y : Site m)(ha : a y = a' y) :
    actualOldNativeRawReverseLikelihood432 G U a b (y,none) =
      actualOldNativeRawReverseLikelihood432 G U a' b' (y,none) := by
  simp only [actualOldNativeRawReverseLikelihood432, actualOldNativeRawSiteRelativeLikelihood432,ha]

theorem actualEmittedRawBondLikelihoodTagLocalJan02(e : Link m)
    (hl : a e.1 = a' e.1) (hr : a (advance e.1 e.2) = a' (advance e.1 e.2))
    (hb : b e = b' e) :
    actualOldNativeRawReverseLikelihood432 G U a b (e.1,some e.2) =
      actualOldNativeRawReverseLikelihood432 G U a' b' (e.1,some e.2) := by
  classical
  have havg:=actualEmittedRawAverageTagLocalJan02 G U a a' e hl hr
  have hOK:rawBondOK432 G U a e↔rawBondOK432 G U a' e:=by
    unfold rawBondOK432
    rw [havg]
  unfold actualOldNativeRawReverseLikelihood432 actualOldNativeRawBondRelativeLikelihood432
    actualOldNativeRawBondBranchWeight432
  change (Fintype.card TagB:ℝ) * (if rawBondOK432 G U a e then _ else _) =
    (Fintype.card TagB:ℝ) * (if rawBondOK432 G U a' e then _ else _)
  by_cases h:rawBondOK432 G U a e
  · simp only [if_pos h,if_pos (hOK.mp h),hb]
  · simp only [if_neg h,if_neg (fun h' => h (hOK.mpr h')),hb]

theorem actualEmittedRawLikelihoodPhysicalTagLocalJan02
    (key : ActualOldNativeReverseLikelihoodKey432 m)
    (hread : ∀ l ∈ actualOldNativeRawFullLikelihoodKeyReads432 G key,U l=V l)
    (ha : a (fromNativeSite key.1) = a' (fromNativeSite key.1))
    (hb : ∀ μ, key.2=some μ →
      a (advance (fromNativeSite key.1) μ) = a' (advance (fromNativeSite key.1) μ) ∧
      b (fromNativeSite key.1,μ) = b' (fromNativeSite key.1,μ)) :
    actualOldNativeRawReverseLikelihoodKey432 G U a b key =
      actualOldNativeRawReverseLikelihoodKey432 G V a' b' key := by
  rw [actualOldNativeRawFullLikelihoodKeyLocal432 G U V a b key hread]
  obtain ⟨y,k⟩:=key
  cases k with
  | none =>
    exact actualEmittedRawSiteLikelihoodTagLocalJan02 G V a a' b b' (fromNativeSite y) ha
  | some μ =>
    exact actualEmittedRawBondLikelihoodTagLocalJan02 G V a a' b b' (fromNativeSite y,μ)
      ha (hb μ rfl).1 (hb μ rfl).2

end
end XuGap.ActualOldReverseRawTaggedPredictor432
