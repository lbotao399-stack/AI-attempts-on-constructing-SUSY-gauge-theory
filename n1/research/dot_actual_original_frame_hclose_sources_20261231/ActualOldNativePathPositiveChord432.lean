import ActualOldStraightConnectorIncidence432
import ActualOldRectPairPositivePrice432

/-! Literal actual native signed route's positive stored-link
read. Negative step reads the inverse of its true lower
predecessor; chord inverse has the same positive value.
This is a nonlinear compact transport chord upper, valid
on all real fields not just weak charts. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualCoarseBoxChord851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def actualOldStoredStepChord432(U:Config n)(x:Site n):Step→ℝ
  | .inl i=>chord (U (x,i))
  | .inr i=>chord (U (retreat x i,i))

def actualOldRoutePositiveChord432(U:Config n):(Site n)→List Step→ℝ
  | _,[]=>0
  | x,s::p=>actualOldStoredStepChord432 U x s+
      actualOldRoutePositiveChord432 U (stepEnd x s) p

theorem actualOldStoredStepChordEq432(U:Config n)(x:Site n)(s:Step):
    chord (stepUnit U x s)=actualOldStoredStepChord432 U x s:=by
  cases s <;> simp [stepUnit,actualOldStoredStepChord432,nativeChordInv]

theorem actualOldRoutePositiveChordBound432(U:Config n)(x:Site n)(p:List Step):
    chord (signedTransport U x p)≤actualOldRoutePositiveChord432 U x p:=by
  induction p generalizing x with
  | nil=>simp [signedTransport,actualOldRoutePositiveChord432,chord]
  | cons s p ih=>
    change chord (stepUnit U x s*signedTransport U (stepEnd x s) p)≤_
    exact (nativeChordMul _ _).trans (by
      rw [actualOldRoutePositiveChord432,actualOldStoredStepChordEq432]
      exact add_le_add_left (ih _) _)

theorem actualOldRoutePositiveChordAppend432(U:Config n)(x:Site n)(p q:List Step):
    actualOldRoutePositiveChord432 U x (p++q)=
      actualOldRoutePositiveChord432 U x p+
      actualOldRoutePositiveChord432 U (endSigned x p) q:=by
  induction p generalizing x with
  | nil=>simp [actualOldRoutePositiveChord432,endSigned]
  | cons s p ih=>simp [actualOldRoutePositiveChord432,endSigned,ih,add_assoc]

theorem actualOldAxisPositiveChordRead432(U:Config n)(x:Site n)(i:Fin 4)(z:ℤ):
    actualOldRoutePositiveChord432 U x (axisRoute i z)=
      ∑k:Fin z.natAbs,chord (U (if z<0 then
        retreat (endSigned x (List.replicate k.val (.inr i))) i
      else endSigned x (List.replicate k.val (.inl i)),i)):=by
  have hpos:∀m:ℕ,∀x:Site n,actualOldRoutePositiveChord432 U x (List.replicate m (.inl i))=
    ∑k:Fin m,chord (U (endSigned x (List.replicate k.val (.inl i)),i)):=by
    intro m
    induction m with
    | zero=>simp [actualOldRoutePositiveChord432]
    | succ m ih=>intro x;rw [List.replicate_succ,actualOldRoutePositiveChord432,Fin.sum_univ_succ,ih]
                 simp [actualOldStoredStepChord432,endSigned,stepEnd,List.replicate_succ]
  have hneg:∀m:ℕ,∀x:Site n,actualOldRoutePositiveChord432 U x (List.replicate m (.inr i))=
    ∑k:Fin m,chord (U (retreat (endSigned x (List.replicate k.val (.inr i))) i,i)):=by
    intro m
    induction m with
    | zero=>simp [actualOldRoutePositiveChord432]
    | succ m ih=>intro x;rw [List.replicate_succ,actualOldRoutePositiveChord432,Fin.sum_univ_succ,ih]
                 simp [actualOldStoredStepChord432,endSigned,stepEnd,List.replicate_succ]
  unfold axisRoute
  by_cases h:z<0
  · simpa [h] using hneg z.natAbs x
  · simpa [h] using hpos z.natAbs x

end Step17Source.Occupied.Marked
