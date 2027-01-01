import B7ActualOldNativeDoubledParityReplicaCount432

/-! Exact old physical fundamental plaquette and raw Wilson price on the
actual doubled parity replica. Not the interacting effective action. -/
noncomputable section
namespace B7ActualOldNativeDoubledNode
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
variable {n:ℕ} [NeZero n] [n.AtLeastTwo]

theorem groupFace_fundamental {m:ℕ} [NeZero m] (U:Config m)(z:Site m)(a b:Fin 4):
    fundamental (groupFace U z a b)=plaquette U z a b := rfl

def wilsonPrice (U:Mat2):ℝ:=1-traceReal U/2

theorem unit_wilsonPrice : wilsonPrice (fundamental (1:SU2))=0 := by
  norm_num [wilsonPrice,traceReal,fundamental,XuGap.ActualSU2HaarU01.mat,Matrix.trace,Fin.sum_univ_two]

theorem replica_face_price (l:Config n)(z:Site (2*n))(a b:Fin 4)(hab:a≠b):
    wilsonPrice (plaquette (parityReplica l) z a b)=
      if (coord z a).val%2=1 ∧ (coord z b).val%2=1 then wilsonPrice (plaquette l (parent z) a b) else 0 := by
  classical
  rw [←groupFace_fundamental,replica_face l z a b hab]
  by_cases h:(coord z a).val%2=1 ∧ (coord z b).val%2=1
  · have h':isOdd z a ∧ isOdd z b:=h
    rw [if_pos h',if_pos h,groupFace_fundamental]
  · have h':¬(isOdd z a ∧ isOdd z b):=h
    rw [if_neg h',if_neg h,unit_wilsonPrice]

theorem replica_oriented_face_sum (l:Config n)(a b:Fin 4)(hab:a≠b):
    (∑z:Site (2*n),wilsonPrice (plaquette (parityReplica l) z a b))=
      4*∑x:Site n,wilsonPrice (plaquette l x a b) := by
  classical
  simp_rw [replica_face_price l _ a b hab]
  exact face_replica_sum (fun x=>wilsonPrice (plaquette l x a b)) a b hab

theorem replica_full_wilson (l:Config n):
    (∑a:Fin 4,∑b:Fin 4,if a<b then ∑z:Site (2*n),wilsonPrice (plaquette (parityReplica l) z a b) else 0)=
      4*∑a:Fin 4,∑b:Fin 4,if a<b then ∑x:Site n,wilsonPrice (plaquette l x a b) else 0 := by
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split
  · next h=> exact replica_oriented_face_sum l a b (ne_of_lt h)
  · next h=> simp

end B7ActualOldNativeDoubledNode
