import ActualPaperNativeOrderedReplicaPathCrossingPrice432

/-! Ordered physical coarse reads for the actual centered replica. The
list retains all occurrences, including repeated links and negative stored
predecessors. Interior identity links are removed for every external V. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaParent851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairPathCompatibility851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def actualPaperCopiedReadFactors432 (L:ℕ)(x:Site n):List Step→List (Link m × Bool)
  | [] => []
  | s::p =>
    let e:=stepStoredLink x s
    let tail:=actualPaperCopiedReadFactors432 L (stepEnd x s) p
    if crosses L e.1 e.2 then
      ((physicalParent L e.1,e.2),match s with | .inl _=>true | .inr _=>false)::tail
    else tail

def actualPaperCopiedReadFactor432 (V:Config m)(e:Link m × Bool):SU2 :=
  if e.2 then V e.1 else (V e.1)⁻¹

theorem actualPaperCopiedReadFactorsLength432 (L:ℕ)(x:Site n)(p:List Step):
    (actualPaperCopiedReadFactors432 (m:=m) L x p).length =
      actualPaperReplicaPathCrossingReads432 L x p := by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    unfold actualPaperReplicaPathCrossingReads432 at ih ⊢
    rw [actualRouteReads,List.countP_cons]
    cases s <;> simp [actualPaperCopiedReadFactors432,stepStoredLink,ih] <;> split <;> simp_all

theorem actualPaperCopiedReadFactorsWord432 (L:ℕ)(V:Config m)(x:Site n)(p:List Step):
    signedTransport (centeredReplica L V) x p =
      ((actualPaperCopiedReadFactors432 L x p).map (actualPaperCopiedReadFactor432 V)).prod:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    cases s with
    | inl j=>
      by_cases hc:crosses L x j
      · simp [signedTransport,stepUnit,actualPaperCopiedReadFactors432,stepStoredLink,centeredReplica,hc,actualPaperCopiedReadFactor432,ih]
      · simp [signedTransport,stepUnit,actualPaperCopiedReadFactors432,stepStoredLink,centeredReplica,hc,ih]
    | inr j=>
      by_cases hc:crosses L (retreat x j) j
      · simp [signedTransport,stepUnit,actualPaperCopiedReadFactors432,stepStoredLink,centeredReplica,hc,actualPaperCopiedReadFactor432,ih]
      · simp [signedTransport,stepUnit,actualPaperCopiedReadFactors432,stepStoredLink,centeredReplica,hc,ih]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperCopiedReadFactorsLength432
#print axioms Step17Source.Occupied.Marked.actualPaperCopiedReadFactorsWord432
