import ActualOldOrdinaryOriginalCommonRoot432
/-! Actual common coarse root is preserved by the same shifted
fine residue and its actual integer carry. This closes the
two original route endpoint predicates in the local weak pair. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryOriginalShiftedLiftSite432(N L:ℕ)(hL:0<L)(z:LiftVector)(r:HistAlias L)(u:LiftVector):
    let c:=actualOldOrdinaryFineShiftCarry432 L r u
    let r':=actualOldOrdinaryFineShiftResidue432 L hL r u
    (fun i:Fin 4=>(((L:ℤ)*z i+(r i).val:ℤ):ZMod N)+(u i:ZMod N))=
      (fun i:Fin 4=>(((L:ℤ)*(z i+c i)+(r' i).val:ℤ):ZMod N)):=by
  dsimp only []
  funext i
  have hh:=actualOldOrdinaryFineShiftOffset432 L hL r u i
  unfold actualHistAliasOffset432 at hh
  have hi:(L:ℤ)*z i+(r i).val+u i=
      (L:ℤ)*(z i+actualOldOrdinaryFineShiftCarry432 L r u i)+
      (actualOldOrdinaryFineShiftResidue432 L hL r u i).val:=by
    rw [mul_add];omega
  exact (by simpa only [Int.cast_add] using congrArg (fun (n:ℤ)=>(n:ZMod N)) hi)

theorem actualOldOrdinaryOriginalCommonRootShift432(N M L:ℕ)[NeZero N][NeZero M]
    (hL:0<L)(hNM:N=L*M)(z:LiftVector)(r:HistAlias L)(spin:Fin 4)(d u:LiftVector)(particle:Bool):
    let c:=actualOldOrdinaryFineShiftCarry432 L r u
    let y:Fin 4→ZMod M:=fun i=>(z i-d i:ℤ)
    let x:Fin 4→ZMod N:=fun i=>((L:ℤ)*z i+(r i).val:ℤ)
    let x':Fin 4→ZMod N:=fun i=>x i+(u i:ZMod N)
    let root:=actualOldOrdinaryOriginalSmoothRoot432 N M L y
    let q:=actualOldOrdinaryActualEndDisplacement432 (!particle) (d+c)
    let route:=canonicalRoute (actualOldOrdinaryOriginalFreeLift432 L
      (actualOldOrdinaryOriginalFineCellIndex432 N L hL x' spin).1 q particle)
    actualOldOrdinaryOriginalRouteEnd432 N (if particle then root else x') route=
      (if particle then x' else root):=by
  let c:=actualOldOrdinaryFineShiftCarry432 L r u
  let r':=actualOldOrdinaryFineShiftResidue432 L hL r u
  let y:Fin 4→ZMod M:=fun i=>(z i-d i:ℤ)
  let x:Fin 4→ZMod N:=fun i=>((L:ℤ)*z i+(r i).val:ℤ)
  let x':Fin 4→ZMod N:=fun i=>x i+(u i:ZMod N)
  let x'' :Fin 4→ZMod N:=fun i=>((L:ℤ)*(z i+c i)+(r' i).val:ℤ)
  let root:=actualOldOrdinaryOriginalSmoothRoot432 N M L y
  let q:=actualOldOrdinaryActualEndDisplacement432 (!particle) (d+c)
  have hx:x'=x'':=actualOldOrdinaryOriginalShiftedLiftSite432 N L hL z r u
  have hy:(fun i:Fin 4=>(((z+c) i-(d+c) i:ℤ):ZMod M))=y:=by
    funext i
    change (((z i+c i)-(d i+c i):ℤ):ZMod M)=((z i-d i:ℤ):ZMod M)
    congr 1 <;> ring
  have h:=actualOldOrdinaryOriginalCommonRootPath432 N M L hL hNM (z+c) r' spin (d+c) particle
  dsimp only [] at h
  change actualOldOrdinaryOriginalRouteEnd432 N (if particle then root else x')
    (canonicalRoute (actualOldOrdinaryOriginalFreeLift432 L
      (actualOldOrdinaryOriginalFineCellIndex432 N L hL x' spin).1 q particle))=
      (if particle then x' else root)
  rw [hx]
  rw [hy] at h
  exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalShiftedLiftSite432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCommonRootShift432
