import ActualOldNativePhysicalRowReadSupport432
import ActualOldNativeRawFullReadRoster432
/-! Exact native signed path jet value locality by recursion on actual
ordered positive and predecessor inverse reads, no analytic fitted
branch and no finite difference approximation. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeGroupedPathPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]
theorem actualOldNativePathJetValueLocal432(U V:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step)(k:ℕ)
    (h:∀l∈actualRouteReads x p,U l=V l):pathJet U X x p k=pathJet V X x p k:=by
  induction p generalizing x k with
  | nil=>rfl
  | cons s p ih=>
    simp only [pathJet]
    apply Finset.sum_congr rfl
    intro j _
    have htail:=ih (stepEnd x s) (k-j) (fun l hl=>h l (by
      cases s <;>exact List.mem_cons_of_mem _ hl))
    rw [htail]
    have hh:stepJet U X x s j=stepJet V X x s j:=by
      cases s with
      | inl i=>
        simp only [stepJet]
        rw [h (x,i) (by simp [actualRouteReads,stepStoredLink])]
      | inr i=>
        simp only [stepJet]
        rw [h (retreat x i,i) (by simp [actualRouteReads,stepStoredLink])]
    rw [hh]

variable (N:ℕ+)
local instance b1JetLocalN:NeZero N.val:=⟨N.ne_zero⟩
theorem actualOldNativeDirectDFReadLocal432(U V:Config N.val)(f:RegisteredFace N.val)(q:Link N.val×Fin 3)(c:Fin 3)
    (h:∀l∈actualOldOrdinaryFacePotential432 f,U l=V l):
    actualNativeCurvatureJet U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) q.1 q.2 c=
      actualNativeCurvatureJet V f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) q.1 q.2 c:=by
  unfold actualNativeCurvatureJet
  rw [actualOldNativePathJetValueLocal432 U V _ _ _ _ (fun l hl=>h l (by
    unfold actualOldOrdinaryFacePotential432
    rw [actualOldRouteStoredLinksEq432]
    exact List.mem_toFinset.mpr hl))]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePathJetValueLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectDFReadLocal432
