import ActualPaperNativeCopiedReadFactors432

/-! The exact ordered filtered word's individual coarse descriptors all
come from genuine original stored crossing occurrences. This support
statement alone makes no claim that an arbitrary path is monotone. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaParent851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairPathCompatibility851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualPaperCopiedReadFactorsMember432 (L:ℕ)(x:Site n)(p:List Step)
    (f:Link m × Bool)(hf:f∈actualPaperCopiedReadFactors432 L x p):
    ∃e∈actualRouteReads x p, crosses L e.1 e.2 ∧
      f.1=(physicalParent L e.1,e.2):=by
  induction p generalizing x with
  | nil=>simp [actualPaperCopiedReadFactors432] at hf
  | cons s p ih=>
    by_cases hc:crosses L (stepStoredLink x s).1 (stepStoredLink x s).2
    · simp only [actualPaperCopiedReadFactors432,hc,if_true,List.mem_cons] at hf
      rcases hf with h|h
      · subst f
        exact ⟨stepStoredLink x s,by simp [actualRouteReads],hc,rfl⟩
      · obtain ⟨e,he,hc',hh⟩:=ih (stepEnd x s) h
        exact ⟨e,by simp [actualRouteReads,he],hc',hh⟩
    · simp only [actualPaperCopiedReadFactors432,hc,if_false] at hf
      obtain ⟨e,he,hc',hh⟩:=ih (stepEnd x s) hf
      exact ⟨e,by simp [actualRouteReads,he],hc',hh⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperCopiedReadFactorsMember432
