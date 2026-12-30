import OriginalActualReplicaParent851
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

def fromNativeSite (x:NativeSite m):Site m:=
  (⟨(x 0).val,ZMod.val_lt _⟩,⟨(x 1).val,ZMod.val_lt _⟩,
   ⟨(x 2).val,ZMod.val_lt _⟩,⟨(x 3).val,ZMod.val_lt _⟩)

theorem fromNativeSiteCoord (x:NativeSite m)(j:Fin 4):
    ((coord (fromNativeSite x) j).val:ZMod m)=x j:=by
  fin_cases j <;> simp [coord,fromNativeSite]

omit [NeZero m] in
theorem siteCoordInjective (x y:Site m)
    (h:∀j,((coord x j).val:ZMod m)=((coord y j).val:ZMod m)):x=y:=by
  have hv (j:Fin 4):coord x j=coord y j:=by
    apply Fin.ext
    have hb:=congrArg ZMod.val (h j)
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (coord x j).isLt,Nat.mod_eq_of_lt (coord y j).isLt] using hb
  rcases x with ⟨x0,x1,x2,x3⟩
  rcases y with ⟨y0,y1,y2,y3⟩
  have h0:x0=y0:=hv 0
  have h1:x1=y1:=hv 1
  have h2:x2=y2:=hv 2
  have h3:x3=y3:=hv 3
  simp [h0,h1,h2,h3]

def physicalParent (L:ℕ)(x:Site n):Site m:=fromNativeSite (nativeCenteredParent L x)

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

def centeredReplica (L:ℕ)(U:Config m):Config n:=
  fun e=>if crosses L e.1 e.2 then U (physicalParent L e.1,e.2) else 1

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
