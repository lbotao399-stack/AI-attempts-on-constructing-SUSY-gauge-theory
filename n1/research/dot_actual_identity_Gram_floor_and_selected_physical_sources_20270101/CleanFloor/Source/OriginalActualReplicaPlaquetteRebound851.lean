import ActualOldNativeFineCenterCore432
import ActualOldNativeCopyWeakFromCoarseBall432
import OriginalActualReplicaParentRebound851
import OriginalActualRepairPathCompatibility851
import Mathlib.Tactic

/-! Exact physical centered replica on native fine links.
Internal edges are identity and each crossing edge is the actual
coarse link. The four native plaquette factors collapse to the coarse
plaquette if and only if both directions cross; otherwise cancel. -/
namespace XuGap.ActualReplicaPlaquette851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualReplicaParent851 ActualU1GaugeAdmissionU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

theorem physicalParentAdvance (L:ℕ)(hn:n=L*m)(x:Site n)(j:Fin 4):
    physicalParent (m:=m) L (advance x j)=
      if crosses L x j then advance (physicalParent (m:=m) L x) j
      else physicalParent (m:=m) L x:=by
  classical
  apply siteCoordInjective
  intro i
  have hp:=parentAdvance (m:=m) L hn x j i
  unfold physicalParent
  rw [fromNativeSiteCoord,hp]
  by_cases h:crosses L x j
  · simp only [h,if_true,and_true,coordAdvance]
    by_cases he:j=i
    · simp [he,fromNativeSiteCoord,Fin.val_add,ZMod.natCast_mod]
    · simp [he,fromNativeSiteCoord]
  · simp [h,fromNativeSiteCoord]

theorem centeredReplicaPlaquette (L:ℕ)(hn:n=L*m)(U:Config m)(x:Site n)
    (j i:Fin 4)(hji:j≠i):
    plaquetteGroup (centeredReplica L U) x j i =
      if crosses L x j ∧ crosses L x i then plaquetteGroup U (physicalParent L x) j i else 1:=by
  classical
  unfold plaquetteGroup centeredReplica
  simp only [crossesOther L x j i hji,crossesOther L x i j hji.symm,
    physicalParentAdvance L hn x j,physicalParentAdvance L hn x i]
  by_cases hj:crosses L x j <;> by_cases hi:crosses L x i <;> simp [hj,hi]

end
end XuGap.ActualReplicaPlaquette851
#print axioms XuGap.ActualReplicaPlaquette851.physicalParentAdvance
#print axioms XuGap.ActualReplicaPlaquette851.centeredReplicaPlaquette
