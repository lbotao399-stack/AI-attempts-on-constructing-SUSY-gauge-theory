import ActualOldOrdinaryOriginalFreeEndLift432
/-! Same original smooth root on centered Paper coordinates,
pinned ActualOccupiedSmoothAuxiliaryColumn432
blob d3839369d66c6413814c277ad62f45d4b55456ac. Exact physical
stored site residue/parent and particle/hole endpoint displacement,
including signed arbitrary integer cover, not periodic shortest path. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryOriginalSmoothRoot432(N M L:ℕ)(y:Fin 4→ZMod M):Fin 4→ZMod N:=
  fun i=>(L*(y i).val+(L-1)/2:ℕ)

theorem actualOldOrdinaryOriginalParticleEndpoint432(N M L:ℕ)(hL:0<L)
    (y:Fin 4→ZMod M)(r:HistAlias L)(d:LiftVector)(i:Fin 4):
    actualOldOrdinaryOriginalSmoothRoot432 N M L y i+
      (actualOldOrdinaryOriginalFreeLift432 L r d true i:ZMod N)=
      ((L:ℤ)*((y i).val+d i)+(r i).val:ℤ):=by
  unfold actualOldOrdinaryOriginalSmoothRoot432 actualOldOrdinaryOriginalFreeLift432 actualHistAliasOffset432
  simp only [if_true,one_mul]
  simp only [Nat.cast_add,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
  ring

theorem actualOldOrdinaryOriginalHoleEndpoint432(N L:ℕ)[NeZero N](hL:0<L)
    (x:Fin 4→ZMod N)(spin:Fin 4)(d:LiftVector)(i:Fin 4):
    x i+(actualOldOrdinaryOriginalFreeLift432 L
      (actualOldOrdinaryOriginalFineCellIndex432 N L hL x spin).1 d false i:ZMod N)=
      ((L:ℤ)*(((x i).val/L:ℕ)+d i)+((L-1)/2:ℕ):ℤ):=by
  rw [actualOldOrdinaryOriginalFreeLiftAtSite432]
  have hc:((x i).val:ZMod N)=((x i).val%L:ℕ)+(L:ZMod N)*((x i).val/L:ℕ):=by
    simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (fun n:ℕ=>(n:ZMod N))
      (Nat.mod_add_div (x i).val L).symm
  have hxc:x i=((x i).val%L:ℕ)+(L:ZMod N)*((x i).val/L:ℕ):=
    (ZMod.natCast_zmod_val (x i)).symm.trans hc
  nth_rw 1 [hxc]
  simp only [Bool.false_eq_true,if_false,neg_one_mul,
    Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_neg]
  ring

theorem actualOldOrdinaryOriginalFreeLiftLength432(L:ℕ)(hL:0<L)(hodd:L%2=1)
    (r:HistAlias L)(d:LiftVector)(particle:Bool):
    actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 L r d particle)≤
      L*actualOrdinaryEllCoverLength432 d+2*L:=by
  unfold actualOrdinaryEllCoverLength432 actualOldOrdinaryOriginalFreeLift432
  calc
    _≤∑i:Fin 4,(L*(d i).natAbs+L/2):=by
      apply Finset.sum_le_sum
      intro i _
      apply (Int.natAbs_add_le _ _).trans
      have hs:(if particle then (1:ℤ) else -1).natAbs=1:=by cases particle <;> norm_num
      rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,hs,one_mul]
      apply Nat.add_le_add_left
      unfold actualHistAliasOffset432
      have hh:((r i).val:ℤ)-(((L-1)/2:ℕ):ℤ)≤L/2:=by
        have h:=(r i).isLt
        omega
      have hh':-(L/2:ℤ)≤((r i).val:ℤ)-(((L-1)/2:ℕ):ℤ):=by omega
      omega
    _≤_:=by rw [Finset.sum_add_distrib,←Finset.mul_sum];simp [nsmul_eq_mul];omega
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalParticleEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalHoleEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFreeLiftLength432
