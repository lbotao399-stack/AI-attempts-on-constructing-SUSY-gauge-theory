import ActualNativePhysicalWeightDominatesLift432
import ActualNativePhysicalLeafLiftLen432
import ActualNativePhysicalBareProjectionReach432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

theorem actualNativePhysicalBandProjectionWeightDom432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config m)(cut:NativeSite m)(η K:ℝ)(rm:Link m→List Read)(stride:ℕ)(hstride:0<stride)(a:ℝ)(ha:0≤a)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=toNativeSite e.1):
    ActualNativePhysicalWeightDominatesLift432 (actualOldNativeBandProjection432 F U cut η K rm stride a) a:=by
  have hA:=actualNativePhysicalWeightDomOfLiftLen432 ha (actualNativePhysicalBandTransportLiftLen432 F U cut rm stride hstride a s hs)
  have hE:=actualNativePhysicalWeightDomOfLiftLen432 ha (actualNativePhysicalBandErrorLiftLen432 F U cut η K rm stride hstride a s hs)
  exact ((ActualNativePhysicalWeightDominatesLift432.one a).add
    (hA.mul ha (ActualNativePhysicalWeightDominatesLift432.series actualOldNativeBandBinomialCoefficient432 (hE.pow ha)))).scale (1/2)

theorem actualNativePhysicalBareProjectionWeightDom432(cut:NativeSite n)(V:Config n)(rm:Link n→List Read)(a:ℝ)(ha:0≤a)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(s:Read→NativeSite m)
    (hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1):
    ActualNativePhysicalWeightDominatesLift432 (actualOldNativeBareInitialCutColorProjectionBank432 cut V rm 1 a) a:=by
  let k:=actualOldNativeBareBlockLength432
  have H:=actualNativePhysicalWeightDomOfLiftLen432 ha (actualNativePhysicalBareBlockLiftLen432 (actualOldNativeBareCutH432 cut) V 1 (actualOldNativeBareCutHRange432 cut) rm a L hL hn s hs)
  have T:=actualNativePhysicalWeightDomOfLiftLen432 ha (actualNativePhysicalBareBlockLiftLen432 (actualOldNativeBareCutSlack432 cut) V 2 (actualOldNativeBareCutSlackRange432 cut) rm a L hL hn s hs)
  have D:=actualNativePhysicalWeightDomOfLiftLen432 ha (actualNativePhysicalBareBlockLiftLen432 (actualOldNativeBareCutCappedPower432 cut · k) V (2*k) (actualNativePhysicalBareCappedRange432 cut k) rm a L hL hn s hs)
  have hp:∀j,ActualNativePhysicalWeightDominatesLift432 (ActualCountableColorPath.series (fun r=>(signCoeff (j*k+r):ℂ))
    (fun r=>if r<k then ActualCountableColorPath.mul
      (ActualCountableColorPath.pow (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut V k) (2*k) rm 1 a) j)
      (ActualCountableColorPath.pow (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutSlack432 cut V) 2 rm 1 a) r)
      else ActualCountableColorPath.zero)) a:=by
    intro j
    apply ActualNativePhysicalWeightDominatesLift432.series
    intro r
    by_cases hr:r<k
    · rw [if_pos hr];exact (D.pow ha j).mul ha (T.pow ha r)
    · rw [if_neg hr];exact ActualNativePhysicalWeightDominatesLift432.zero a
  exact ((ActualNativePhysicalWeightDominatesLift432.one a).add
    ((H.mul ha (ActualNativePhysicalWeightDominatesLift432.series (fun _=>1) hp)).scale (1/16))).scale (1/2)

theorem actualNativePhysicalAFWeightDom432{S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {a:ℝ}(u:ActualNativePhysicalWeightDominatesLift432 S a)(z:ℂ):
    ActualNativePhysicalWeightDominatesLift432 (actualOldNativeColorAF432 S z) a:=by
  intro i j p hp
  cases i with
  | inl i=>simp [actualOldNativeColorAF432,actualOldNativeBandLiftLength432]
  | inr q=>exact (u.adj.scale (Complex.exp (z/2))) q.val j p hp
theorem actualNativePhysicalAGWeightDom432{S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {a:ℝ}(u:ActualNativePhysicalWeightDominatesLift432 S a)(z:ℂ):
    ActualNativePhysicalWeightDominatesLift432 (actualOldNativeColorAG432 S z) a:=by
  intro i j p hp
  cases i with
  | inl q=>exact (u.scale (Complex.exp (z/2))) q.val j p hp
  | inr i=>simp [actualOldNativeColorAG432,actualOldNativeBandLiftLength432]
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
theorem actualNativePhysicalGramWeightDom432
    {S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
    {H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {a:ℝ}(ha:0≤a)(u:ActualNativePhysicalWeightDominatesLift432 S a)(p:ActualNativePhysicalWeightDominatesLift432 P a)
    (b:ActualNativePhysicalWeightDominatesLift432 B a)(h:ActualNativePhysicalWeightDominatesLift432 H a)(z:ℂ):
    ActualNativePhysicalWeightDominatesLift432 (actualOldNativeColorGram432 S P B H z) a:=
  let RF:=(actualNativePhysicalAFWeightDom432 u z).mul ha b
  let RFs:=((actualNativePhysicalAFWeightDom432 u (star z)).mul ha b).adj
  let RG:=actualNativePhysicalAGWeightDom432 u z
  let RGs:=(actualNativePhysicalAGWeightDom432 u (star z)).adj
  let Hc:=(ActualNativePhysicalWeightDominatesLift432.one a).add (h.scale (-1))
  ((RF.mul ha p).mul ha RFs).add ((RG.mul ha Hc).mul ha RGs)

theorem actualNativePhysicalCompressionProductWeightDom432
    {S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
    {H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {A:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
    {a:ℝ}(ha:0≤a)(u:ActualNativePhysicalWeightDominatesLift432 S a)(p:ActualNativePhysicalWeightDominatesLift432 P a)
    (b:ActualNativePhysicalWeightDominatesLift432 B a)(h:ActualNativePhysicalWeightDominatesLift432 H a)
    (v:ActualNativePhysicalWeightDominatesLift432 A a)(z ζ:ℂ):
    ActualNativePhysicalWeightDominatesLift432 (actualOldNativeCompressionProduct432 S P B H z ζ A) a:=
  ((actualNativePhysicalGramWeightDom432 ha u p b h z).add
    ((ActualNativePhysicalWeightDominatesLift432.one a).scale (-ζ))).mul ha v
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandProjectionWeightDom432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBareProjectionWeightDom432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalCompressionProductWeightDom432
