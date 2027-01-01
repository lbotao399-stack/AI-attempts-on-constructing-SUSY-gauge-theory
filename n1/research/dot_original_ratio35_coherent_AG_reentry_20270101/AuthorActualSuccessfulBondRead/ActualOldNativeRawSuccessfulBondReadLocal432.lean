import ActualOldNativeRawRootedMinimumLocal432
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeQuaternionChord851
  ActualNativeGroupedPathPrice851 ActualPredictorTrueMean851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

theorem actualOldNativeRawSuccessfulBondAverageReadLocal432(U V:Config n)(a:Site m→TagA)
    (e:Link m)
    (hUL:rawSiteOK432 G U e.1)(hUR:rawSiteOK432 G U (advance e.1 e.2))
    (hVL:rawSiteOK432 G V e.1)(hVR:rawSiteOK432 G V (advance e.1 e.2))
    (hp:∀y,(y=e.1∨y=advance e.1 e.2)→∀i j o,
      ∀l∈actualRouteReads (G.site y i) (G.pairPath y i j o), U l=V l)
    (hl:∀j:TagB,∀l∈actualRouteReads (G.site e.1 (G.sampleLeft e j))
      (List.replicate G.L (.inl e.2)),U l=V l):
    rawBondAverage432 G U a e=rawBondAverage432 G V a e:=by
  have hL:=actualOldNativeRawRootedMinimumReadLocal432 G U V e.1 (hp _ (Or.inl rfl))
  have hR:=actualOldNativeRawRootedMinimumReadLocal432 G U V (advance e.1 e.2) (hp _ (Or.inr rfl))
  have hc:rawConnector432 G U a e=rawConnector432 G V a e:=by
    funext j
    unfold rawConnector432 rawSelectedFrame432
    simp only [if_pos hUL,if_pos hUR,if_pos hVL,if_pos hVR,hL,hR]
    rw [actualTransportReads U V _ _ (hl j)]
  unfold rawBondAverage432
  rw [hc]

theorem actualOldNativeNormalizedGroupCongr432(X Y:QSpace)(hX:X≠0)(hY:Y≠0)(he:X=Y):
    normalizedGroup X hX=normalizedGroup Y hY:=by subst Y;rfl

theorem actualOldNativeRawSuccessfulBondReadLocal432(U V:Config n)(a:Site m→TagA)
    (b:Link m→TagB)(hδ:G.δQ≤1)(e:Link m)
    (hUL:rawSiteOK432 G U e.1)(hUR:rawSiteOK432 G U (advance e.1 e.2))
    (hVL:rawSiteOK432 G V e.1)(hVR:rawSiteOK432 G V (advance e.1 e.2))
    (hUB:rawBondOK432 G U a e)(hVB:rawBondOK432 G V a e)
    (hp:∀y,(y=e.1∨y=advance e.1 e.2)→∀i j o,
      ∀l∈actualRouteReads (G.site y i) (G.pairPath y i j o), U l=V l)
    (hl:∀j:TagB,∀l∈actualRouteReads (G.site e.1 (G.sampleLeft e j))
      (List.replicate G.L (.inl e.2)),U l=V l):
    rawPredictor432 G U a b hδ e=rawPredictor432 G V a b hδ e:=by
  have hmean:=actualOldNativeRawSuccessfulBondAverageReadLocal432 G U V a e
    hUL hUR hVL hVR hp hl
  unfold rawPredictor432 rawSelectedBond432
  simp only [dif_pos hUB,dif_pos hVB]
  exact actualOldNativeNormalizedGroupCongr432 _ _ _ _ hmean

end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeNormalizedGroupCongr432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawSuccessfulBondAverageReadLocal432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawSuccessfulBondReadLocal432
