import ActualOldNativeSinePathQuadraticCore432
import ActualOldNativeCopyWeakFromCoarseBall432

/-! Actual physical centered replica ordered path: interior copied
stored links are exactly identity; each genuine crossing reads one
actual coarse link, negative steps the stored predecessor inverse.
Thus chord norm prices only occurrences of physical crossings,
including repetitions and the period-one coarse seam. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaParent851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairPathCompatibility851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def actualPaperReplicaPathCrossingReads432(L:ℕ)(x:Site n)(p:List Step):ℕ:=
  (actualRouteReads x p).countP (fun e=>decide (crosses L e.1 e.2))

theorem actualPaperReplicaPathCrossingChord432 (L:ℕ)(V:Config m)(x:Site n)(p:List Step)(δ:ℝ)
    (hd:0≤δ)
    (hRead:∀e∈actualRouteReads x p,crosses L e.1 e.2→
      chord (V (physicalParent L e.1,e.2))≤δ):
    chord (signedTransport (centeredReplica L V) x p)≤
      (actualPaperReplicaPathCrossingReads432 L x p:ℝ)*δ:=by
  classical
  have hone:chord (1:SU2)=0:=by
    unfold chord traceReal
    rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
    norm_num [Matrix.trace,Fin.sum_univ_two]
  induction p generalizing x with
  | nil=>simp [signedTransport,actualPaperReplicaPathCrossingReads432,actualRouteReads,hone]
  | cons s p ih=>
    have htail:∀e∈actualRouteReads (stepEnd x s) p,crosses L e.1 e.2→
        chord (V (physicalParent L e.1,e.2))≤δ:=by
      intro e he hc
      exact hRead e (by simp [actualRouteReads,he]) hc
    let e:=stepStoredLink x s
    have hs:chord (stepUnit (centeredReplica L V) x s)≤
        if crosses L e.1 e.2 then δ else 0:=by
      have hmem:e∈actualRouteReads x (s::p):=by simp [actualRouteReads,e]
      cases s with
      | inl j=>
        dsimp [e,stepStoredLink,stepUnit,centeredReplica]
        by_cases hc:crosses L x j
        · simp only [hc,if_true]
          exact hRead (x,j) (by simp [actualRouteReads,stepStoredLink]) hc
        · simp [hc,hone]
      | inr j=>
        dsimp [e,stepStoredLink,stepUnit,centeredReplica]
        by_cases hc:crosses L (retreat x j) j
        · simp only [hc,if_true,chordInv]
          exact hRead (retreat x j,j) (by simp [actualRouteReads,stepStoredLink]) hc
        · simp [hc,hone]
    have hh:=nativeChordMul (stepUnit (centeredReplica L V) x s)
          (signedTransport (centeredReplica L V) (stepEnd x s) p)
    have ht:=ih (stepEnd x s) htail
    change chord (stepUnit (centeredReplica L V) x s*
      signedTransport (centeredReplica L V) (stepEnd x s) p)≤_
    unfold actualPaperReplicaPathCrossingReads432 at ht ⊢
    rw [actualRouteReads,List.countP_cons]
    by_cases hc:crosses L e.1 e.2
    · simp only [e] at hc
      simp [hc,e,add_mul] at hs ⊢
      linarith
    · simp [hc,e,add_mul] at hs ⊢
      linarith

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperReplicaPathCrossingChord432
