import ActualOldNativeFineCenterCore432
import ActualOldReplicaCoordAdvanceCore432
import OriginalActualNativeCanonicalLiftPath851

/-! Exact geometry-only original straight endpoint donors; noncoimport
variants of full OriginalActualReplicaStraight851/RepairCompatiblePair851.
All statements and proofs unchanged. -/
namespace XuGap.ActualReplicaStraight851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
 ActualReplicaParent851 ActualReplicaPlaquette851 ActualNativePathEdit948
noncomputable section
variable {n:ℕ}[NeZero n]

def straightEnd (x:Site n)(j:Fin 4)(k:ℕ):Site n:=
  endSigned x (List.replicate k (.inl j))

theorem straightEnd_succ (x:Site n)(j:Fin 4)(k:ℕ):
    straightEnd x j (k+1)=advance (straightEnd x j k) j:=by
  unfold straightEnd
  rw [List.replicate_succ',endSigned_append]
  rfl

theorem straightEndCoord (x:Site n)(j i:Fin 4)(k:ℕ):
    coord (straightEnd x j k) i =
      if j=i then coord x i+(Fin.ofNat n k) else coord x i:=by
  induction k with
  | zero=>by_cases h:j=i <;> simp [straightEnd,endSigned,h]
  | succ k ih=>
    rw [straightEnd_succ,coordAdvance,ih]
    by_cases h:j=i
    · simp only [h,if_true,add_assoc]
      congr 1
      apply Fin.ext
      change (k%n+1%n)%n=(k+1)%n
      exact (Nat.add_mod k 1 n).symm
    · simp [h]


end
end XuGap.ActualReplicaStraight851
namespace XuGap.ActualRepairCompatiblePair851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851 ActualReplicaPlaquette851 ActualReplicaParent851 ActualReplicaStraight851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
theorem fineCenterStraightEnd (L:ℕ)(hL:0<L)(hn:n=L*m)(y:Site m)(j:Fin 4):
    straightEnd (fineCenter L hL hn y) j L=fineCenter L hL hn (advance y j):=by
  apply siteCoordInjective
  intro i
  congr 1
  rw [straightEndCoord,fineCenterCoord L hL hn,coordAdvance]
  by_cases he:j=i
  · simp only [he,if_true,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod]
    rw [fineCenterCoord L hL hn]
    rw [show L*(coord y i).val+L=L*((coord y i).val+1) by ring]
    rw [show ((L*((coord y i).val+1))%n)=((L*((coord y i).val+1))%(L*m)) by rw [←hn]]
    rw [Nat.mul_mod_mul_left]
    rw [show ((1:Fin m).val)=1%m from rfl,Nat.add_mod_mod]
  · simp [he,fineCenterCoord L hL hn]


end
end XuGap.ActualRepairCompatiblePair851
#print axioms XuGap.ActualRepairCompatiblePair851.fineCenterStraightEnd
