import XuGap.ActualNativeCommonCoverTagHaar948
import XuGap.ActualStationaryRawHaarGaugeChart944

/-! Actual common-cover held site/bond tag cylinder with genuine
tag-dependent endpoint frame multiplications on the retained raw
Haar factors. The frame multiplications are held fixed inside each
conditional integral, not independent interacting gauges. -/
namespace XuGap.ActualNativeCommonCoverTagGaugeHaar948
open XuGap.MagneticGrid
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeCommonCoverQueryEquiv948
open XuGap.ActualNativeCommonCoverSiteEquiv948
open XuGap.ActualStationaryNativeCommonTagHaarCylinder944
open XuGap.ActualStationaryNativeCommonTagCylinder944
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryRawHaarGaugeChart944
open XuGap.ActualStationaryNativeTagHaarCylinder944
open XuGap.ActualFiniteSU2OverlapU01 (Site SU2)
variable {n n' m m':ℕ} [NeZero m] [NeZero m']
variable {X S BQ A B T T' I J J':Type} [Fintype S] [Fintype BQ]
    [Fintype A] [Fintype B] [Fintype T] [Fintype T'] [Fintype I] [Fintype J] [Fintype J']
noncomputable section

theorem actual_common_cover_tag_gauge_haar_read (r:FlatSite m)(q:FlatSite m')
    (p:X→Index)(R:ℤ)(hp:∀ x i,|p x i|≤R)(hr:2*R<(m:ℤ))(hq:2*R<(m':ℤ))
    (sv:S→X)(x y:BQ→X)(s:BQ→Step)(hstep:∀ t,p (y t)=p (x t)+stepVector (s t))
    (β:ℝ)(hβ:0≤β)
    (D:NativeTagHaarData (n:=n) (A:=A) (B:=B) (T:=T)
      (fun z:Site m=>z∈actualSiteKeySet r p sv)
      (fun e:Query m=>e∈actualQuerySet r p x s) I J β)
    (D':NativeTagHaarData (n:=n') (A:=A) (B:=B) (T:=T')
      (fun z:Site m'=>z∈actualSiteKeySet q p sv)
      (fun e:Query m'=>e∈actualQuerySet q p x s) I J' β)
    (hs:∀ k a,D.X.localSite k a=D'.X.localSite
      (actualCommonSiteEquiv r q p R hp hr hq sv k) a)
    (hb:∀ i e j,D.X.localBond i e j=D'.X.localBond
      (fun k=>i ((actualCommonSiteEquiv r q p R hp hr hq sv).symm k))
      (actualCommonQueryEquiv r q p R hp hr hq x y s hstep e) j)
    (g h:({z:Site m // z∈actualSiteKeySet r p sv}→A)→
      ({e:Query m // e∈actualQuerySet r p x s}→B)→I→SU2)
    (hQ:∀ i j,D'.localQ
      (fun k=>i ((actualCommonSiteEquiv r q p R hp hr hq sv).symm k))
      (fun e=>j ((actualCommonQueryEquiv r q p R hp hr hq x y s hstep).symm e))=
      gaugeEquiv (g i j) (h i j) (D.localQ i j))
    (hf:∀ i j v,D.f i j v=D'.f
      (fun k=>i ((actualCommonSiteEquiv r q p R hp hr hq sv).symm k))
      (fun e=>j ((actualCommonQueryEquiv r q p R hp hr hq x y s hstep).symm e))
      (gaugeEquiv (g i j) (h i j) v)):
    D.fullRead=D'.fullRead:=by
  rw [D.full_eq hβ,D'.full_eq hβ]
  apply nativeCommonTagCylinder D.localCylinder D'.localCylinder
    (actualCommonSiteEquiv r q p R hp hr hq sv)
    (actualCommonQueryEquiv r q p R hp hr hq x y s hstep) hs hb
  intro i j
  change haarTagLocalRead β D.localQ D.f i j =
    haarTagLocalRead β D'.localQ D'.f
      (fun k=>i ((actualCommonSiteEquiv r q p R hp hr hq sv).symm k))
      (fun e=>j ((actualCommonQueryEquiv r q p R hp hr hq x y s hstep).symm e))
  unfold haarTagLocalRead
  rw [hQ i j]
  exact rawGaugeRead β (g i j) (h i j) (D.localQ i j) (D.f i j) _ (hf i j)

end
end XuGap.ActualNativeCommonCoverTagGaugeHaar948

#print axioms XuGap.ActualNativeCommonCoverTagGaugeHaar948.actual_common_cover_tag_gauge_haar_read
