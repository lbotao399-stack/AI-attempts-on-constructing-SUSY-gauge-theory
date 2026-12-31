import ActualOldNativeRectPairRoutePrice432

/-! Positive pair path price uses only true internal positive
rectangle edges, not boundary-outside fake links. The stored
lower axial ordinal is strictly below p−1, including a
negative traversal. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators

def actualOldRectInternalEdge432(p:ℕ)(x:ActualStationaryRectPoint432 p)(i:Fin 4):Prop:=
  (x i).val+1<p

theorem actualOldRectStoredOccurrenceInternal432(p:ℕ)(o:FrameOrder)
    (a b:ActualStationaryRectPoint432 p)(i:Fin 4)(k:ActualRectAxisOccurrence432 p a b i):
    actualOldRectInternalEdge432 p (actualRectAxisStoredEdge432 p o a b i k) i:=by
  unfold actualOldRectInternalEdge432 actualRectAxisStoredEdge432 actualOrderedRectSegmentEdge432
  simp only [if_pos rfl]
  unfold actualRectAxisStoredIndex432
  by_cases h:actualRectAxisDifference432 p a b i<0
  · simp only [dif_pos h]
    have ha:=(a i).isLt
    have hh:0<(a i).val:=by unfold actualRectAxisDifference432 at h;omega
    omega
  · simp only [dif_neg h]
    have hk:=k.isLt
    have hb:=(b i).isLt
    have hd:(actualRectAxisDifference432 p a b i).natAbs=(b i).val-(a i).val:=by
      unfold actualRectAxisDifference432 at *
      omega
    rw [hd] at hk
    omega

def actualOldRectInternalPrice432(p:ℕ)(f:ActualStationaryRectPoint432 p→Fin 4→ℝ)
    (x:ActualStationaryRectPoint432 p)(i:Fin 4):ℝ:=
  if actualOldRectInternalEdge432 p x i then f x i else 0

theorem actualOldRectPairInternalPrice432(p:ℕ)(o:FrameOrder)
    (a b:ActualStationaryRectPoint432 p)(f:ActualStationaryRectPoint432 p→Fin 4→ℝ):
    actualOldRectPairPositivePrice432 p o a b f=
      actualOldRectPairPositivePrice432 p o a b (actualOldRectInternalPrice432 p f):=by
  unfold actualOldRectPairPositivePrice432
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  simp [actualOldRectInternalPrice432,actualOldRectStoredOccurrenceInternal432]

variable {n:ℕ}[NeZero n]

theorem actualOldNativeRectPairChordTotal432(U:Config n)(root:Site n)(p:ℕ)(o:FrameOrder):
    (∑a:ActualStationaryRectPoint432 p,∑b:ActualStationaryRectPoint432 p,
      chord (signedTransport U (actualOldFramePatchSite432 root p a)
        (actualOldFramePatchPath432 p o a b)))≤
      (p:ℝ)^5*∑x:ActualStationaryRectPoint432 p,∑i:Fin 4,
        actualOldRectInternalPrice432 p (fun x i=>chord (U (actualOldFramePatchSite432 root p x,i))) x i:=by
  calc
    _≤∑a:ActualStationaryRectPoint432 p,∑b:ActualStationaryRectPoint432 p,
      actualOldRoutePositiveChord432 U (actualOldFramePatchSite432 root p a)
        (actualOldFramePatchPath432 p o a b):=Finset.sum_le_sum (fun a _=>Finset.sum_le_sum
          (fun b _=>actualOldRoutePositiveChordBound432 U _ _))
    _=∑a:ActualStationaryRectPoint432 p,∑b:ActualStationaryRectPoint432 p,
      actualOldRectPairPositivePrice432 p o a b (actualOldRectInternalPrice432 p
        (fun x i=>chord (U (actualOldFramePatchSite432 root p x,i)))):=by
      simp_rw [actualOldNativeRectPairRoutePrice432,actualOldRectPairInternalPrice432]
    _≤_:=actualOldRectPairPositivePriceSum432 p o _ (fun x i=>by
      unfold actualOldRectInternalPrice432
      split <;> positivity)

end Step17Source.Occupied.Marked
