import XuGap.ActualNativeCompleteTreeGaugeCompare948
import XuGap.ActualNativeCommonCoverSiteEquiv948

/-! Complete retained physical site, bond AND tree rosters on a real
common chart. All needed tree choices stay in the conditional
predictor/read, with their original weights. Endpoints may depend
on the actual held three tag tuples. -/
namespace XuGap.ActualNativeCommonCoverTreeGaugeHaar948
open XuGap.MagneticGrid
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeCommonCoverQueryEquiv948
open XuGap.ActualNativeCommonCoverSiteEquiv948
open XuGap.ActualNativeCompleteTreeGaugeData948
open XuGap.ActualNativeCompleteTreeGaugeCompare948
open XuGap.ActualNativeCompleteTreeTagReindex948
open XuGap.ActualStationaryRawHaarGaugeChart944
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualFiniteSU2OverlapU01 (Site SU2)
variable {n n' m m':ℕ} [NeZero m] [NeZero m']
variable {X STag BQ TTag A B T I J J':Type}
variable [Fintype STag] [Fintype BQ] [Fintype TTag]
variable [Fintype A] [Fintype B] [Fintype T] [Fintype I] [Fintype J] [Fintype J']
variable {S O S' O':Type*} {β:ℝ}
noncomputable section

theorem actual_common_cover_complete_tree_haar_read (r:FlatSite m)(q:FlatSite m')
    (p:X→Index)(R:ℤ)(hp:∀ x i,|p x i|≤R)(hr:2*R<(m:ℤ))(hq:2*R<(m':ℤ))
    (sv:STag→X)(tv:TTag→X)(x y:BQ→X)(s:BQ→Step)
    (hstep:∀ t,p (y t)=p (x t)+stepVector (s t))(hβ:0≤β)
    (D:CompleteTreeData (n:=n) (A:=A) (B:=B) (T:=T) (I:=I) (J:=J) (S:=S) (O:=O) (β:=β)
      (fun z:Site m=>z∈actualSiteKeySet r p sv)
      (fun e:Query m=>e∈actualQuerySet r p x s)
      (fun z:Site m=>z∈actualSiteKeySet r p tv))
    (D':CompleteTreeData (n:=n') (A:=A) (B:=B) (T:=T) (I:=I) (J:=J') (S:=S') (O:=O') (β:=β)
      (fun z:Site m'=>z∈actualSiteKeySet q p sv)
      (fun e:Query m'=>e∈actualQuerySet q p x s)
      (fun z:Site m'=>z∈actualSiteKeySet q p tv))
    (hs:∀ k a,D.siteWeight k a=D'.siteWeight
      (actualCommonSiteEquiv r q p R hp hr hq sv k) a)
    (hb:∀ i e j,D.bondWeight i e j=D'.bondWeight
      (fun k=>i ((actualCommonSiteEquiv r q p R hp hr hq sv).symm k))
      (actualCommonQueryEquiv r q p R hp hr hq x y s hstep e) j)
    (ht:∀ k a,D.treeWeight k a=D'.treeWeight
      (actualCommonSiteEquiv r q p R hp hr hq tv k) a)
    (g h:({z:Site m // z∈actualSiteKeySet r p sv}→A)→
      ({e:Query m // e∈actualQuerySet r p x s}→B)→
      ({z:Site m // z∈actualSiteKeySet r p tv}→T)→I→SU2)
    (hQ:∀ i j k,D'.qLocal
      (fun z=>i ((actualCommonSiteEquiv r q p R hp hr hq sv).symm z))
      (fun e=>j ((actualCommonQueryEquiv r q p R hp hr hq x y s hstep).symm e))
      (fun z=>k ((actualCommonSiteEquiv r q p R hp hr hq tv).symm z))=
      gaugeEquiv (g i j k) (h i j k) (D.qLocal i j k))
    (hf:∀ i j k v,D.f i j k v=D'.f
      (fun z=>i ((actualCommonSiteEquiv r q p R hp hr hq sv).symm z))
      (fun e=>j ((actualCommonQueryEquiv r q p R hp hr hq x y s hstep).symm e))
      (fun z=>k ((actualCommonSiteEquiv r q p R hp hr hq tv).symm z))
      (gaugeEquiv (g i j k) (h i j k) v)):
    D.fullRead=D'.fullRead:=
  completeTreeGaugeCompare D D' hβ
    (actualCommonSiteEquiv r q p R hp hr hq sv)
    (actualCommonQueryEquiv r q p R hp hr hq x y s hstep)
    (actualCommonSiteEquiv r q p R hp hr hq tv)
    hs hb ht g h hQ hf

end
end XuGap.ActualNativeCommonCoverTreeGaugeHaar948

#print axioms XuGap.ActualNativeCommonCoverTreeGaugeHaar948.actual_common_cover_complete_tree_haar_read
