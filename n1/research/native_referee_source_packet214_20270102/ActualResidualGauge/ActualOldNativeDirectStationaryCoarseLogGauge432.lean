import ActualOldNativeFirstRootLogGauge432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
/-- The actual OLD first stationary measurement uses its direct fine
Wilson stationary field and coarse stationary field. No corrected
held repair or new selection is inserted into this numerical germ. -/
def actualOldNativeDirectStationaryPair432(V:Config n)(U:Config m):ActualOldNativeHeldPair432 n m:=⟨V,U,V,V⟩
theorem actualOldNativeDirectStationaryPairGauge432(V:Config n)(U:Config m)(f:Site n→SU2)(g:Site m→SU2):
    actualOldNativeDirectStationaryPair432 (gaugeFrame f V) (gaugeFrame g U)=
      actualOldNativeJointGaugeHeldPair432 (actualOldNativeDirectStationaryPair432 V U) f g:=rfl

def actualOldNativeDirectStationaryRootLogSum432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (V:Config n)(U:Config m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readF readX:Link n→List Read)(readC:Link m→List Read)
    (lo hi:ℝ)(i:ActualOldNativeSpinCompression432 n m):ℂ:=
  let p:=actualOldNativeDirectStationaryPair432 V U
  let A:=actualOldNativeFirstRootContourFamily432 L hL hn p cutF cutC η K a readX readF readC 0
  ∑'r:(A.bank 0).Path i i,actualOldNativeRootLogPathDifference432 A
    (actualOldNativeFirstRootContourFlat432 L hL hn cutF cutC η K a readX readF readC)
    (actualOldNativeFirstRootContourFlatMatch432 L hL hn p cutF cutC η K a readX readF readC 0) lo hi i r

theorem actualOldNativeDirectStationaryRootLogGauge432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (V:Config n)(U:Config m)(f:Site n→SU2)(g:Site m→SU2)(hfg:∀y,f (fineCenter L hL hn y)=g y)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readF readX:Link n→List Read)(readC:Link m→List Read)(lo hi:ℝ)(i:ActualOldNativeSpinCompression432 n m):
    actualOldNativeDirectStationaryRootLogSum432 L hL hn (gaugeFrame f V) (gaugeFrame g U) cutF cutC η K a readF readX readC lo hi i=
      actualOldNativeDirectStationaryRootLogSum432 L hL hn V U cutF cutC η K a readF readX readC lo hi i:=by
  let p:=actualOldNativeDirectStationaryPair432 V U
  let P:=actualOldNativeJointGaugeHeldPair432 p f g
  let A:=actualOldNativeFirstRootContourFamily432 L hL hn P cutF cutC η K a readX readF readC 0
  let B:=actualOldNativeFirstRootContourFamily432 L hL hn p cutF cutC η K a readX readF readC 0
  let h:=actualOldNativeFirstResolventShape432 L hL hn P p cutF cutC η K a readX readF readC 0 0 0 0
  let Flat:=actualOldNativeFirstRootContourFlat432 L hL hn cutF cutC η K a readX readF readC
  let aMatch:=actualOldNativeFirstRootContourFlatMatch432 L hL hn P cutF cutC η K a readX readF readC 0
  let bMatch:=actualOldNativeFirstRootContourFlatMatch432 L hL hn p cutF cutC η K a readX readF readC 0
  change (∑'r:(A.bank 0).Path i i,actualOldNativeRootLogPathDifference432 A Flat aMatch lo hi i r)=
    ∑'r:(B.bank 0).Path i i,actualOldNativeRootLogPathDifference432 B Flat bMatch lo hi i r
  calc
    _=∑'r:(A.bank 0).Path i i,actualOldNativeRootLogPathDifference432 B Flat bMatch lo hi i (h.shape i i r):=by
      apply tsum_congr;intro r
      exact actualOldNativeFirstRootLogGauge432 L hL hn p cutF cutC η K a readX readF readC f g hfg 0 lo hi i r
    _=_:=(h.shape i i).tsum_eq (fun r=>actualOldNativeRootLogPathDifference432 B Flat bMatch lo hi i r)

def actualOldNativeDirectStationaryCoarseLogSum432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (V:Config n)(U:Config m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readF readX:Link n→List Read)(readC:Link m→List Read)(lo hi:ℝ)(y:NativeSite m):ℂ:=
  ∑i:ActualOldNativeSpinCompression432 n m,if actualOldNativeCompressionRootParent432 L i=y then
    actualOldNativeDirectStationaryRootLogSum432 L hL hn V U cutF cutC η K a readF readX readC lo hi i else 0
theorem actualOldNativeDirectStationaryCoarseLogGauge432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (V:Config n)(U:Config m)(f:Site n→SU2)(g:Site m→SU2)(hfg:∀y,f (fineCenter L hL hn y)=g y)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readF readX:Link n→List Read)(readC:Link m→List Read)(lo hi:ℝ)(y:NativeSite m):
    actualOldNativeDirectStationaryCoarseLogSum432 L hL hn (gaugeFrame f V) (gaugeFrame g U) cutF cutC η K a readF readX readC lo hi y=
      actualOldNativeDirectStationaryCoarseLogSum432 L hL hn V U cutF cutC η K a readF readX readC lo hi y:=by
  unfold actualOldNativeDirectStationaryCoarseLogSum432
  apply Finset.sum_congr rfl
  intro i _
  rw [actualOldNativeDirectStationaryRootLogGauge432 L hL hn V U f g hfg]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectStationaryCoarseLogGauge432
