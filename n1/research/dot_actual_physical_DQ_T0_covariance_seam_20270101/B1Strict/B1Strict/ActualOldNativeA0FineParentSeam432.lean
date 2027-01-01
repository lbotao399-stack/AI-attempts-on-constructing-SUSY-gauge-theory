import ActualOldNativeA0CoarseFourierShift432

/-! Literal same original modular parent and actual centered residue
after a stored forward link. On a cell crossing the physical period
wrap is absorbed by the coarse ZMod parent; fine residue resets. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

theorem actualOldNativeA0DigitAdvance432 {N M L:ℕ}
    [NeZero N][NeZero M](hNM:N=L*M)(hL:0<L)(hN:1<N)(x:ZMod N):
    let b:=if x.val%L+1=L then 1 else 0
    ((x+1).val/L:ZMod M)=(x.val/L:ZMod M)+(b:ℕ) ∧
    (((x+1).val%L:ℕ):ℤ)=((x.val%L:ℕ):ℤ)+1-(L:ℤ)*(b:ℕ) :=by
  let r:=x.val%L
  let q:=x.val/L
  have hq:r+L*q=x.val:=Nat.mod_add_div x.val L
  have hr:r<L:=Nat.mod_lt _ hL
  have hx:x.val<N:=ZMod.val_lt _
  have hqm:q<M:= (Nat.div_lt_iff_lt_mul hL).mpr (by simpa [hNM,mul_comm] using hx)
  have hx1:(x+1).val=(x.val+1)%N:=by
    rw [ZMod.val_add,ZMod.val_one'' (by omega:N≠1)]
  dsimp only
  by_cases hc:x.val%L+1=L
  · rw [if_pos hc]
    have hc':r+1=L:=hc
    have he:x.val+1=L*(q+1):=by nlinarith [hq,hc']
    by_cases hw:q+1=M
    · have heN:x.val+1=N:=by exact he.trans ((congrArg (L*·) hw).trans hNM.symm)
      rw [hx1,heN,Nat.mod_self,Nat.zero_div,Nat.zero_mod,Nat.cast_zero,Nat.cast_zero,Nat.cast_one]
      constructor
      · change (0:ZMod M)=(q:ZMod M)+1
        rw [←Nat.cast_one,←Nat.cast_add,hw,ZMod.natCast_self]
      · change (0:ℤ)=(r:ℤ)+1-(L:ℤ)*1
        omega
    · have hw':q+1<M:=by omega
      have heN:x.val+1<N:=he.trans_lt ((Nat.mul_lt_mul_of_pos_left hw' hL).trans_eq hNM.symm)
      have hdiv:(x.val+1)/L=q+1:=by rw [he,Nat.mul_comm,Nat.mul_div_cancel _ hL]
      have hmod:(x.val+1)%L=0:=by rw [he,Nat.mul_mod_right]
      rw [hx1,Nat.mod_eq_of_lt heN,hdiv,hmod,Nat.cast_zero,Nat.cast_one]
      exact ⟨by change ((q+1:ℕ):ZMod M)=(q:ZMod M)+1;push_cast;rfl,by omega⟩
  · rw [if_neg hc]
    have hr':r+1<L:=by omega
    have he:x.val+1=(r+1)+L*q:=by omega
    have heN:x.val+1<N:=by
      rw [he,hNM]
      have hh:L*(q+1)≤L*M:=Nat.mul_le_mul_left L (by omega)
      nlinarith [hr']
    have hdiv:(x.val+1)/L=q:=by
      rw [he,Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt hr',zero_add]
    have hmod:(x.val+1)%L=r+1:=by rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr']
    rw [hx1,Nat.mod_eq_of_lt heN,hdiv,hmod,Nat.cast_zero,Nat.cast_zero,add_zero,mul_zero,sub_zero]
    exact ⟨rfl,by push_cast;rfl⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0DigitAdvance432
