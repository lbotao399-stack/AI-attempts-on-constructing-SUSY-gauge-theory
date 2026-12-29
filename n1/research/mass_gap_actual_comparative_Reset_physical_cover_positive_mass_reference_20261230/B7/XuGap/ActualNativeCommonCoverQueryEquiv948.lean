import XuGap.ActualNativeCommonCoverQueryKeys948

/-! The exact finite read roster is a bijection of distinct physical
forward link keys, not a bijection of repeated path occurrences.
This is the actual reindexing input to the existing Haar cylinder
receiver. -/
namespace XuGap.ActualNativeCommonCoverQueryEquiv948
open XuGap.MagneticGrid
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryCommonLiftForward944
open XuGap.ActualStationaryShortChartRepeatedDeck944
open XuGap.ActualNativeCommonCoverQueryKeys948
variable {n m:ℕ} [NeZero n] [NeZero m] {X I:Type} [Fintype I]
noncomputable section

def actualQuerySet (r:FlatSite n)(p:X→Index)(x:I→X)(s:I→Step):Finset (Query n):=
  Finset.univ.image (occurrenceQuery (liftedSite r p) x s)

def queryRepresentative (r:FlatSite n)(p:X→Index)(x:I→X)(s:I→Step)
    (a:{q:Query n // q∈actualQuerySet r p x s}):I:=
  Classical.choose (Finset.mem_image.mp a.property)

theorem queryRepresentative_read (r:FlatSite n)(p:X→Index)(x:I→X)(s:I→Step)
    (a:{q:Query n // q∈actualQuerySet r p x s}):
    occurrenceQuery (liftedSite r p) x s (queryRepresentative r p x s a)=a.val:=
  (Classical.choose_spec (Finset.mem_image.mp a.property)).2

def commonQueryOccurrence (r:FlatSite n)(p:X→Index)(x:I→X)(s:I→Step)(i:I):
    {q:Query n // q∈actualQuerySet r p x s}:=
  ⟨occurrenceQuery (liftedSite r p) x s i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

def actualCommonQueryEquiv (r:FlatSite n)(q:FlatSite m)(p:X→Index)(R:ℤ)
    (hb:∀ x i,|p x i|≤R)(hn:2*R<(n:ℤ))(hm:2*R<(m:ℤ))
    (x y:I→X)(s:I→Step)(hstep:∀ t,p (y t)=p (x t)+stepVector (s t)):
    {a:Query n // a∈actualQuerySet r p x s} ≃
    {a:Query m // a∈actualQuerySet q p x s} where
  toFun a:=commonQueryOccurrence q p x s (queryRepresentative r p x s a)
  invFun a:=commonQueryOccurrence r p x s (queryRepresentative q p x s a)
  left_inv a:=by
    apply Subtype.ext
    change occurrenceQuery (liftedSite r p) x s (queryRepresentative q p x s
      (commonQueryOccurrence q p x s (queryRepresentative r p x s a)))=a.val
    rw [←queryRepresentative_read r p x s a]
    apply (actual_common_query_key_iff r q p R hb hn hm x y s hstep _ _).mpr
    exact queryRepresentative_read q p x s _
  right_inv a:=by
    apply Subtype.ext
    change occurrenceQuery (liftedSite q p) x s (queryRepresentative r p x s
      (commonQueryOccurrence r p x s (queryRepresentative q p x s a)))=a.val
    rw [←queryRepresentative_read q p x s a]
    apply (actual_common_query_key_iff r q p R hb hn hm x y s hstep _ _).mp
    exact queryRepresentative_read r p x s _

theorem actualCommonQueryEquiv_read (r:FlatSite n)(q:FlatSite m)(p:X→Index)(R:ℤ)
    (hb:∀ x i,|p x i|≤R)(hn:2*R<(n:ℤ))(hm:2*R<(m:ℤ))
    (x y:I→X)(s:I→Step)(hstep:∀ t,p (y t)=p (x t)+stepVector (s t))(i:I):
    actualCommonQueryEquiv r q p R hb hn hm x y s hstep
      (commonQueryOccurrence r p x s i)=commonQueryOccurrence q p x s i:=by
  apply Subtype.ext
  change occurrenceQuery (liftedSite q p) x s
    (queryRepresentative r p x s (commonQueryOccurrence r p x s i))=
      occurrenceQuery (liftedSite q p) x s i
  apply (actual_common_query_key_iff r q p R hb hn hm x y s hstep _ _).mp
  exact queryRepresentative_read r p x s _

end
end XuGap.ActualNativeCommonCoverQueryEquiv948

#print axioms XuGap.ActualNativeCommonCoverQueryEquiv948.queryRepresentative_read
#print axioms XuGap.ActualNativeCommonCoverQueryEquiv948.actualCommonQueryEquiv
#print axioms XuGap.ActualNativeCommonCoverQueryEquiv948.actualCommonQueryEquiv_read
