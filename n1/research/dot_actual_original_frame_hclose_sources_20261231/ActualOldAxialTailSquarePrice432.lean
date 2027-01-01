import ActualOldAxialSignedInsertion432
import OriginalActualLocalRepairPathFit851

/-! Exact actual signed Stokes square price for the positive
inserted edge and each later true axial ordinal. Positive or
negative j uses its own actual lower predecessor. One actual
physical matrix chord is bounded by 2 group chords (original
native face price theorem). Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualLocalRepairPathFit851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldSignedSquarePriceAppend432(U:Config n)(x:Site n)(s:Step)(p q:List Step):
    signedSquarePrice U x s (p++q)=signedSquarePrice U x s p+
      signedSquarePrice U (endSigned x p) s q:=by
  induction p generalizing x with
  | nil=>simp [signedSquarePrice,endSigned]
  | cons t p ih=>simp [signedSquarePrice,endSigned,ih,add_assoc]

theorem actualOldAxisInsertedSquarePrice432(U:Config n)(x:Site n)(i j:Fin 4)(d:ℤ):
    signedSquarePrice U x (.inl i) (axisRoute j d)≤
      2*∑k:Fin d.natAbs,chord (plaquetteGroup U
        (if d<0 then retreat (endSigned x (List.replicate k.val (.inr j))) j
          else endSigned x (List.replicate k.val (.inl j))) i j):=by
  have hpos:∀m:ℕ,∀x:Site n,signedSquarePrice U x (.inl i) (List.replicate m (.inl j))≤
      2*∑k:Fin m,chord (plaquetteGroup U (endSigned x (List.replicate k.val (.inl j))) i j):=by
    intro m
    induction m with
    | zero=>simp [signedSquarePrice]
    | succ m ih=>
      intro x
      rw [List.replicate_succ,signedSquarePrice,Fin.sum_univ_succ]
      have h:=actualFacePriceNative U (x,i,j)
      change facePrice U (x,i,j)≤_ at h
      rw [squarePriceLabel]
      simp [squareLabel,endSigned,stepEnd,List.replicate_succ] at *
      linarith [ih (advance x j)]
  have hneg:∀m:ℕ,∀x:Site n,signedSquarePrice U x (.inl i) (List.replicate m (.inr j))≤
      2*∑k:Fin m,chord (plaquetteGroup U
        (retreat (endSigned x (List.replicate k.val (.inr j))) j) i j):=by
    intro m
    induction m with
    | zero=>simp [signedSquarePrice]
    | succ m ih=>
      intro x
      rw [List.replicate_succ,signedSquarePrice,Fin.sum_univ_succ]
      have h:=actualFacePriceNative U (retreat x j,i,j)
      rw [squarePriceLabel]
      simp [squareLabel,endSigned,stepEnd,List.replicate_succ] at *
      linarith [ih (retreat x j)]
  unfold axisRoute
  by_cases h:d<0
  · simpa [h] using hneg d.natAbs x
  · simpa [h] using hpos d.natAbs x

theorem actualOldRectAxialLaterGroupPrice432(U:Config n)(root:Site n)(p:ℕ)(o:FrameOrder)
    (a b:ActualStationaryRectPoint432 p)(i j:Fin 4):
    signedSquarePrice U (actualOldFramePatchSite432 root p (actualRectPrefixPoint432 p o a b j))
      (.inl i) (axisRoute j (actualRectAxisDifference432 p a b j))≤
      2*∑k:ActualRectAxisOccurrence432 p a b j,chord (plaquetteGroup U
        (actualOldFramePatchSite432 root p (actualOldAxialSlideFace432 p o a b i j k)) i j):=by
  refine (actualOldAxisInsertedSquarePrice432 U _ i j _).trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [actualOldRectAxisNativeStoredRead432]
  rfl

end Step17Source.Occupied.Marked
