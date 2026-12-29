import XuGap.ActualNativeCommonCoverQueryEquiv948

/-! Retained actual site-tag keys under the same physical common lift.
Site keys are reindexed directly: no invented forward-link query is
used to represent a site-only guard. -/
namespace XuGap.ActualNativeCommonCoverSiteEquiv948
open XuGap.MagneticGrid
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualStationaryCommonLiftForward944
open XuGap.ActualStationaryReflectedBandWidth948
open XuGap.ActualNativeRepairShortChart948
open XuGap.ActualFiniteSU2OverlapU01 (Site)
variable {n m:ℕ} [NeZero n] [NeZero m] {X I:Type} [Fintype I]
noncomputable section

def siteKey (r:FlatSite n)(p:X→Index)(v:I→X)(i:I):Site n:=
  (neutralSite n).symm (liftedSite r p (v i))

omit [NeZero m] [Fintype I] in
theorem siteKey_iff (r:FlatSite n)(p:X→Index)(R:ℤ)
    (hb:∀ x i,|p x i|≤R)(hn:2*R<(n:ℤ))(v:I→X)(i j:I):
    siteKey r p v i=siteKey r p v j↔p (v i)=p (v j):=by
  constructor
  · intro h
    exact sup_lift_unique r _ _ R R ((neutralSite n).symm.injective h)
      (hb _) (hb _) (by omega)
  · intro h
    exact congrArg ((neutralSite n).symm ∘ torusShift n r) h

omit [Fintype I] in
theorem common_siteKey_iff (r:FlatSite n)(q:FlatSite m)(p:X→Index)(R:ℤ)
    (hb:∀ x i,|p x i|≤R)(hn:2*R<(n:ℤ))(hm:2*R<(m:ℤ))(v:I→X)(i j:I):
    siteKey r p v i=siteKey r p v j↔siteKey q p v i=siteKey q p v j:=
  (siteKey_iff r p R hb hn v i j).trans (siteKey_iff q p R hb hm v i j).symm

def actualSiteKeySet (r:FlatSite n)(p:X→Index)(v:I→X):Finset (Site n):=
  Finset.univ.image (siteKey r p v)

def siteRepresentative (r:FlatSite n)(p:X→Index)(v:I→X)
    (a:{z:Site n // z∈actualSiteKeySet r p v}):I:=
  Classical.choose (Finset.mem_image.mp a.property)

theorem siteRepresentative_read (r:FlatSite n)(p:X→Index)(v:I→X)
    (a:{z:Site n // z∈actualSiteKeySet r p v}):
    siteKey r p v (siteRepresentative r p v a)=a.val:=
  (Classical.choose_spec (Finset.mem_image.mp a.property)).2

def commonSiteOccurrence (r:FlatSite n)(p:X→Index)(v:I→X)(i:I):
    {z:Site n // z∈actualSiteKeySet r p v}:=
  ⟨siteKey r p v i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

def actualCommonSiteEquiv (r:FlatSite n)(q:FlatSite m)(p:X→Index)(R:ℤ)
    (hb:∀ x i,|p x i|≤R)(hn:2*R<(n:ℤ))(hm:2*R<(m:ℤ))(v:I→X):
    {a:Site n // a∈actualSiteKeySet r p v} ≃
    {a:Site m // a∈actualSiteKeySet q p v} where
  toFun a:=commonSiteOccurrence q p v (siteRepresentative r p v a)
  invFun a:=commonSiteOccurrence r p v (siteRepresentative q p v a)
  left_inv a:=by
    apply Subtype.ext
    change siteKey r p v (siteRepresentative q p v
      (commonSiteOccurrence q p v (siteRepresentative r p v a)))=a.val
    rw [←siteRepresentative_read r p v a]
    apply (common_siteKey_iff r q p R hb hn hm v _ _).mpr
    exact siteRepresentative_read q p v _
  right_inv a:=by
    apply Subtype.ext
    change siteKey q p v (siteRepresentative r p v
      (commonSiteOccurrence r p v (siteRepresentative q p v a)))=a.val
    rw [←siteRepresentative_read q p v a]
    apply (common_siteKey_iff r q p R hb hn hm v _ _).mp
    exact siteRepresentative_read r p v _

theorem actualCommonSiteEquiv_read (r:FlatSite n)(q:FlatSite m)(p:X→Index)(R:ℤ)
    (hb:∀ x i,|p x i|≤R)(hn:2*R<(n:ℤ))(hm:2*R<(m:ℤ))(v:I→X)(i:I):
    actualCommonSiteEquiv r q p R hb hn hm v (commonSiteOccurrence r p v i)=
      commonSiteOccurrence q p v i:=by
  apply Subtype.ext
  change siteKey q p v (siteRepresentative r p v (commonSiteOccurrence r p v i))=siteKey q p v i
  apply (common_siteKey_iff r q p R hb hn hm v _ _).mp
  exact siteRepresentative_read r p v _

end
end XuGap.ActualNativeCommonCoverSiteEquiv948

#print axioms XuGap.ActualNativeCommonCoverSiteEquiv948.siteKey_iff
#print axioms XuGap.ActualNativeCommonCoverSiteEquiv948.actualCommonSiteEquiv
#print axioms XuGap.ActualNativeCommonCoverSiteEquiv948.actualCommonSiteEquiv_read
