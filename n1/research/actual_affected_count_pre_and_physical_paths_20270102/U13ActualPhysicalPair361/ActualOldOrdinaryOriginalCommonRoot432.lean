import ActualOldOrdinaryOriginalFreeDirectPair432
/-! Literal common coarse root: two endpoints x=Lz+r and
x'=x+u use common signed cover d and d+carry. For particle
the coarse-to-fine displacement is +d, for hole -d. Both
native original route endpoints then use the same y=z-d,
not independently chosen root functions. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryOriginalParentLiftCast432(N M L:ℕ)[NeZero M]
    (hNM:N=L*M)(a:ℤ):
    (((L:ℤ)*((a:ZMod M).val:ℤ):ℤ):ZMod N)=(((L:ℤ)*a:ℤ):ZMod N):=by
  have h0:((((a:ZMod M).val:ℤ):ℤ):ZMod M)=(a:ZMod M):=by
    exact_mod_cast ZMod.natCast_zmod_val (a:ZMod M)
  have hM:(M:ℤ)∣((a:ZMod M).val:ℤ)-a:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
    rw [Int.cast_sub,h0,sub_self]
  obtain ⟨k,hk⟩:=hM
  have hN:(N:ℤ)∣(L:ℤ)*((a:ZMod M).val:ℤ)-(L:ℤ)*a:=by
    refine ⟨k,?_⟩
    calc
      _=(L:ℤ)*(((a:ZMod M).val:ℤ)-a):=by ring
      _=_:=by rw [hk,hNM,Nat.cast_mul];ring
  have h:((((L:ℤ)*((a:ZMod M).val:ℤ)-(L:ℤ)*a):ℤ):ZMod N)=0:=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hN
  rw [Int.cast_sub,sub_eq_zero] at h
  exact h

theorem actualOldOrdinaryOriginalCommonRootPath432(N M L:ℕ)[NeZero N][NeZero M]
    (hL:0<L)(hNM:N=L*M)(z:LiftVector)(r:HistAlias L)(spin:Fin 4)(d:LiftVector)(particle:Bool):
    let y:Fin 4→ZMod M:=fun i=>(z i-d i:ℤ)
    let x:Fin 4→ZMod N:=fun i=>((L:ℤ)*z i+(r i).val:ℤ)
    let root:=actualOldOrdinaryOriginalSmoothRoot432 N M L y
    let q:=actualOldOrdinaryActualEndDisplacement432 (!particle) d
    let route:=canonicalRoute (actualOldOrdinaryOriginalFreeLift432 L
      (actualOldOrdinaryOriginalFineCellIndex432 N L hL x spin).1 q particle)
    actualOldOrdinaryOriginalRouteEnd432 N (if particle then root else x) route=
      (if particle then x else root):=by
  dsimp only []
  rw [actualOldOrdinaryOriginalResidueAtLift432 N M L hL hNM z r spin]
  funext i
  rw [actualOldOrdinaryOriginalCanonicalRouteEnd432]
  cases particle <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true,
    actualOldOrdinaryActualEndDisplacement432] <;>
    simp only [actualOldOrdinaryOriginalFreeLift432,actualHistAliasOffset432,
      actualOldOrdinaryOriginalSmoothRoot432,if_true,if_false,Bool.false_eq_true,
      Pi.neg_apply,one_mul,neg_one_mul,Nat.cast_add,Nat.cast_mul,
      Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_neg]
  all_goals
    have h:=actualOldOrdinaryOriginalParentLiftCast432 N M L hNM (z i-d i)
    push_cast at h
    rw [h]
    ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalParentLiftCast432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCommonRootPath432
