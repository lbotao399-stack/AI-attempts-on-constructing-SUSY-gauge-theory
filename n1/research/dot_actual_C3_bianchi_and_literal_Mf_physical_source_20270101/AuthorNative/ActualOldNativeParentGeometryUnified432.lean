import ActualOldNativeResidueGeometryUnified432
import ActualOldLiftGeomMassUnified432

/-! Literal centered native physical A0 root incidence. The
original stationary row reads coarse parent(x)+integer lift,
same color, four ordered axes. Its finite residue determines
the fine source uniquely at fixed parent; no lattice-volume
factor. Physical Paper macro re-entry remains separate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
abbrev A0NativeSite432(n:ℕ+):Type:=Fin 4→ZMod n.val
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)

def actualA0NativeStationaryParent432(x:A0NativeSite432 N):A0NativeSite432 M:=
  fun k=>((x k).val/step.L:ℕ)

def actualA0NativeStationaryCoarseShift432(x:A0NativeSite432 N)(z:LiftVector):A0NativeSite432 M:=
  fun k=>actualA0NativeStationaryParent432 step x k+(z k:ZMod M.val)

include hNM

theorem actualA0NativeStationaryParentVal432(x:A0NativeSite432 N)(k:Fin 4):
    (actualA0NativeStationaryParent432 (M:=M) step x k).val=(x k).val/step.L:=by
  have hx:(x k).val<N.val:=ZMod.val_lt _
  have hlt:(x k).val/step.L<M.val:=
    (Nat.div_lt_iff_lt_mul step.hL).mpr (by simpa [hNM,mul_comm] using hx)
  exact ZMod.val_natCast_of_lt hlt

theorem actualA0NativePhysicalResidueInjectiveOnParent432
    (x y:A0NativeSite432 N)
    (hp:actualA0NativeStationaryParent432 (M:=M) step x=
      actualA0NativeStationaryParent432 (M:=M) step y)
    (hr:actualA0PhysicalResidueDigit432 step x=actualA0PhysicalResidueDigit432 step y):x=y:=by
  funext k
  apply ZMod.val_injective
  have hp':(x k).val/step.L=(y k).val/step.L:=by
    rw [←actualA0NativeStationaryParentVal432 step hNM x k,
      ←actualA0NativeStationaryParentVal432 step hNM y k,hp]
  have hr':(x k).val%step.L=(y k).val%step.L:=by
    exact congrArg (fun r:HistAlias step.L=>(r k).val) hr
  rw [←Nat.mod_add_div (x k).val step.L,←Nat.mod_add_div (y k).val step.L,hp',hr']

/-- True physical root at each coarse site and lifted displacement.
For a fixed (coarse y,z), no more than L^4 fine sites; each
fine residue is an actual digit tuple. -/
theorem actualA0NativeFineSourceCard432(y:A0NativeSite432 M)(z:LiftVector):
    ((Finset.univ:Finset (A0NativeSite432 N)).filter
      (fun x=>actualA0NativeStationaryCoarseShift432 step x z=y)).card≤step.L^4:=by
  classical
  let Q:Finset (A0NativeSite432 N):=Finset.univ.filter
    (fun x=>actualA0NativeStationaryCoarseShift432 step x z=y)
  have hInj:Set.InjOn (actualA0PhysicalResidueDigit432 step (n:=N.val)) (↑Q : Set (A0NativeSite432 N)):=by
    intro x hx y' hy hr
    apply actualA0NativePhysicalResidueInjectiveOnParent432 step hNM x y' _ hr
    funext k
    have hx':actualA0NativeStationaryCoarseShift432 step x z=y:=
      (Finset.mem_filter.mp hx).2
    have hy':actualA0NativeStationaryCoarseShift432 step y' z=y:=
      (Finset.mem_filter.mp hy).2
    have he:=congrFun (hx'.trans hy'.symm) k
    exact add_right_cancel he
  have hc:=Finset.card_le_card_of_injOn (actualA0PhysicalResidueDigit432 step (n:=N.val))
    (fun _ _=>Finset.mem_univ _) hInj
  simpa [Q,HistAlias,Fintype.card_fun] using hc

theorem actualA0NativeFineSourceSpinCard432(y:A0NativeSite432 M)(z:LiftVector):
    ((Finset.univ:Finset (A0NativeSite432 N×Fin 4)).filter
      (fun x=>actualA0NativeStationaryCoarseShift432 step x.1 z=y)).card≤4*step.L^4:=by
  classical
  have he:((Finset.univ:Finset (A0NativeSite432 N×Fin 4)).filter
      (fun x=>actualA0NativeStationaryCoarseShift432 step x.1 z=y))=
      ((Finset.univ:Finset (A0NativeSite432 N)).filter
      (fun x=>actualA0NativeStationaryCoarseShift432 step x z=y))×ˢ
        (Finset.univ:Finset (Fin 4)):=by
    ext x
    simp
  rw [he,Finset.card_product,Finset.card_univ,Fintype.card_fin,mul_comm]
  exact Nat.mul_le_mul_left 4 (actualA0NativeFineSourceCard432 step hNM y z)

omit hNM


end
end Step17Source.Occupied.Marked
