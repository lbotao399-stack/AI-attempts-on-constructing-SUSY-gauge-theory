import ActualOldNativeBareCutProjectionPaths432
import ActualOldNativeScheduledPairBorel432
import XuGap.ActualU1AdjointAlgebraU01
import YM.CF.Lattice.Frame
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
def actualOldNativeAPAdjointHom432 : SU2 →* YM.CF.UNI (Fin 3) where
  toFun g:=⟨adMatrix g,⟨adjoint_unitaryL g,adjoint_unitaryR g⟩⟩
  map_one':=Subtype.ext adjoint_one
  map_mul' g h:=Subtype.ext (adjoint_mul g h)
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
def actualOldNativeAPSiteEquiv432(N:ℕ+):Site N.val≃NativeSite N.val where
  toFun:=toNativeSite
  invFun s:=
    (⟨(s 0).val,ZMod.val_lt _⟩,⟨(s 1).val,ZMod.val_lt _⟩,
      ⟨(s 2).val,ZMod.val_lt _⟩,⟨(s 3).val,ZMod.val_lt _⟩)
  left_inv x:=by
    rcases x with ⟨x0,x1,x2,x3⟩
    simp [toNativeSite,coord,Fin.ext_iff,Nat.mod_eq_of_lt x0.isLt,Nat.mod_eq_of_lt x1.isLt,
      Nat.mod_eq_of_lt x2.isLt,Nat.mod_eq_of_lt x3.isLt]
  right_inv s:=by
    funext i
    fin_cases i <;> simp [toNativeSite,coord,ZMod.natCast_zmod_val]
def actualOldNativeAPSlotEquiv432:Slot N.val≃YM.CF.Lat.Tx N (Fin 3):=
  (actualOldNativeAPSiteEquiv432 N).prodCongr (Equiv.refl (Fin 4×Fin 3))
def actualOldNativeAPLiftConfig432(U:Config N.val):YM.CF.Lat.RLink N SU2:=
  fun e=>U ((actualOldNativeAPSiteEquiv432 N).symm e.1,e.2)
theorem actualOldNativeAPSiteAdvance432(x:Site N.val)(i:Fin 4):
    toNativeSite (advance x i)=toNativeSite x+YM.Lattice.step i:=by
  funext j
  change actualOldNativeCoord432 (advance x i) j=actualOldNativeCoord432 x j+YM.Lattice.step i j
  rw [actualOldNativeCoordAdvance432]
  by_cases h:i=j
  · subst j;simp [YM.Lattice.step]
  · simp [YM.Lattice.step,h,Ne.symm h]
theorem actualOldNativeAPShiftRebind432(U:Config N.val)(cut:NativeSite N.val)(i:Fin 4):
    (YM.CF.Lat.shift actualOldNativeAPAdjointHom432 (actualOldNativeAPLiftConfig432 N U) cut i).submatrix
       (actualOldNativeAPSlotEquiv432 N) (actualOldNativeAPSlotEquiv432 N)=
      actualOldNativeBareCutShift432 cut U i:=by
  classical
  ext p q
  let e:=actualOldNativeAPSiteEquiv432 N
  have hAdv:toNativeSite p.1+YM.Lattice.step i=toNativeSite (advance p.1 i):=
    (actualOldNativeAPSiteAdvance432 N p.1 i).symm
  have hLink:actualOldNativeAPLiftConfig432 N U (toNativeSite p.1,i)=U (p.1,i):=
    congrArg (fun x=>U (x,i)) (e.symm_apply_apply p.1)
  have he:(toNativeSite p.1+YM.Lattice.step i=toNativeSite q.1)↔q.1=advance p.1 i:=by
    rw [hAdv]
    exact ⟨fun h=>(e.injective h).symm,fun h=>congrArg toNativeSite h.symm⟩
  simp only [Matrix.submatrix_apply,YM.CF.Lat.shift,YM.CF.jump_apply,YM.CF.Lat.advance,Equiv.coe_fn_mk]
  change (if toNativeSite p.1+YM.Lattice.step i=toNativeSite q.1 then
    YM.CF.Lat.hop actualOldNativeAPAdjointHom432 (actualOldNativeAPLiftConfig432 N U) cut i (toNativeSite p.1) p.2 q.2 else 0)=_
  unfold actualOldNativeBareCutShift432
  by_cases hp:q.1=advance p.1 i
  · rw [if_pos (he.mpr hp)]
    by_cases hs:p.2.1=q.2.1
    · rw [if_pos ⟨hp,hs⟩]
      simp [YM.CF.Lat.hop,YM.CF.Lat.seam,YM.CF.Lat.color,YM.CF.Lat.hop,Matrix.kroneckerMap_apply,
        Matrix.one_apply,hs,hLink,actualOldNativeAPAdjointHom432,adMatrix]
    · rw [if_neg (fun h=>hs h.2)]
      simp [YM.CF.Lat.hop,YM.CF.Lat.seam,YM.CF.Lat.color,Matrix.kroneckerMap_apply,
        Matrix.one_apply,hs,hLink,actualOldNativeAPAdjointHom432,adMatrix]
  · rw [if_neg (fun h=>hp (he.mp h)),if_neg (fun h=>hp h.1)]
theorem actualOldNativeAPSpinRebind432(M:Matrix (Fin 4) (Fin 4) ℂ):
    (YM.CF.Lat.spin N (Fin 3) M).submatrix
       (actualOldNativeAPSlotEquiv432 N) (actualOldNativeAPSlotEquiv432 N)=
      liftSpin M:=by
  classical
  ext p q
  let e:=actualOldNativeAPSiteEquiv432 N
  have he:(toNativeSite p.1=toNativeSite q.1)↔p.1=q.1:=e.apply_eq_iff_eq
  simp only [Matrix.submatrix_apply,YM.CF.Lat.spin,YM.CF.jump_apply,Equiv.refl_apply]
  change (if toNativeSite p.1=toNativeSite q.1 then
    (M ⊗ₖ (1:Matrix (Fin 3) (Fin 3) ℂ)) p.2 q.2 else 0)=_
  unfold liftSpin
  by_cases hp:p.1=q.1
  · rw [if_pos (he.mpr hp)]
    by_cases hc:p.2.2=q.2.2
    · simp [Matrix.kroneckerMap_apply,Matrix.one_apply,hp,hc]
    · simp [Matrix.kroneckerMap_apply,Matrix.one_apply,hp,hc]
  · rw [if_neg (fun h=>hp (he.mp h)),if_neg (fun h=>hp h.1)]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAPShiftRebind432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAPSpinRebind432
