import ActualOldOrdinaryOriginalFreeEndEndpoint432
import ActualOldOrdinaryShiftedEndCellCauchy432
import Mathlib.Data.Int.ModEq
/-! Actual original val % L residue at a physical periodic site
when N=LM. Integer cover lift may be negative. True common shift
r→r' is the same actual centered residue digit, not just a
separate equivalent roster. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryOriginalResidueAtLift432(N M L:ℕ)[NeZero N](hL:0<L)(hNM:N=L*M)
    (z:LiftVector)(r:HistAlias L)(spin:Fin 4):
    actualOldOrdinaryOriginalFineCellIndex432 N L hL (fun i=>((L:ℤ)*z i+(r i).val:ℤ)) spin=(r,spin):=by
  unfold actualOldOrdinaryOriginalFineCellIndex432
  congr 1
  funext i
  apply Fin.ext
  let t:ℤ:=(L:ℤ)*z i+(r i).val
  let x:ZMod N:=t
  have hx:((x.val:ℤ):ZMod N)=x:=by exact_mod_cast ZMod.natCast_zmod_val x
  have hz:(((x.val:ℤ)-t:ℤ):ZMod N)=0:=by
    rw [Int.cast_sub,hx];change x-x=0;exact sub_self x
  have hN:(N:ℤ)∣((x.val:ℤ)-t):=(ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hz
  have hNL:(L:ℤ)∣(N:ℤ):=by
    rw [hNM,Nat.cast_mul];exact dvd_mul_right _ _
  have hD:(L:ℤ)∣((x.val:ℤ)-t):=dvd_trans hNL hN
  have he:(x.val:ℤ)%(L:ℤ)=t%(L:ℤ):=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hD)
  have ht:t%(L:ℤ)=((r i).val:ℤ):=by
    unfold t
    rw [add_comm,Int.add_mul_emod_self_left]
    apply Int.emod_eq_of_lt (by omega) (by have hh:=(r i).isLt;omega)
  rw [ht] at he
  change x.val%L=(r i).val
  exact_mod_cast he

theorem actualOldOrdinaryOriginalFineResidueShift432(N M L:ℕ)[NeZero N](hL:0<L)(hNM:N=L*M)
    (x:Fin 4→ZMod N)(u:LiftVector)(spin:Fin 4):
    actualOldOrdinaryOriginalFineCellIndex432 N L hL (fun i=>x i+(u i:ZMod N)) spin=
      actualOldOrdinarySpinShiftEquiv432 L hL u (actualOldOrdinaryOriginalFineCellIndex432 N L hL x spin):=by
  let r:=(actualOldOrdinaryOriginalFineCellIndex432 N L hL x spin).1
  let z:LiftVector:=fun i=>((x i).val/L:ℕ)
  let c:=actualOldOrdinaryFineShiftCarry432 L r u
  let r':=actualOldOrdinaryFineShiftResidue432 L hL r u
  have he:(fun i=>x i+(u i:ZMod N))=fun i=>
      (((L:ℤ)*(z i+c i)+(r' i).val:ℤ):ZMod N):=by
    funext i
    have h0:((x i).val:ℤ)=((L:ℤ)*z i+(r i).val):=by
      dsimp [z,r,actualOldOrdinaryOriginalFineCellIndex432]
      exact_mod_cast (Nat.mod_add_div (x i).val L).symm.trans (Nat.add_comm _ _)
    have h1:((r' i).val:ℤ)+(L:ℤ)*c i=(r i).val+u i:=by
      have hh:=actualOldOrdinaryFineShiftOffset432 L hL r u i
      unfold actualHistAliasOffset432 at hh
      change ((r' i).val:ℤ)-(↑(L-1):ℤ)/2+(L:ℤ)*c i=(r i).val-(↑(L-1):ℤ)/2+u i at hh
      omega
    have h2:((x i).val:ℤ)+u i=(L:ℤ)*(z i+c i)+(r' i).val:=by
      rw [mul_add]
      omega
    have hxc:(((x i).val:ℤ):ZMod N)=x i:=by exact_mod_cast ZMod.natCast_zmod_val (x i)
    have hc:=congrArg (fun (a:ℤ)=>(a:ZMod N)) h2
    simpa only [Int.cast_add,hxc] using hc
  rw [he,actualOldOrdinaryOriginalResidueAtLift432 N M L hL hNM (fun i=>z i+c i) r' spin]
  rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalResidueAtLift432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFineResidueShift432
