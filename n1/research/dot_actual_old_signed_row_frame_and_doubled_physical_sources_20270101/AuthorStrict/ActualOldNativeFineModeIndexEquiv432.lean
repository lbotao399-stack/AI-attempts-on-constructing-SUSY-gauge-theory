import ActualOldUncutPhysicalAliasWaveCoreUnified432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N M:ℕ+}
def actualOldNativeFineModeIndexEquiv432 (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val):
    HistAlias M.val×HistAlias L≃HistAlias N.val where
  toFun al i:=⟨(al.1 i).val+M.val*(al.2 i).val,by
    have hm:0<M.val:=M.pos
    have ha: (al.1 i).val<M.val:=(al.1 i).isLt
    have hl: (al.2 i).val<L:=(al.2 i).isLt
    rw [hNM]
    calc
      _<M.val+M.val*(al.2 i).val:=Nat.add_lt_add_right ha _
      _=M.val*((al.2 i).val+1):=by ring
      _≤L*M.val:=by rw [mul_comm L M.val];exact Nat.mul_le_mul_left _ (by omega)⟩
  invFun a:=(fun i=>⟨(a i).val%M.val,Nat.mod_lt _ M.pos⟩,
    fun i=>⟨(a i).val/M.val,by
      apply (Nat.div_lt_iff_lt_mul M.pos).mpr
      rw [←hNM];exact (a i).isLt⟩)
  left_inv al:=by
    apply Prod.ext
    · funext i;apply Fin.ext
      change ((al.1 i).val+M.val*(al.2 i).val)%M.val=(al.1 i).val
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (al.1 i).isLt]
    · funext i;apply Fin.ext
      change ((al.1 i).val+M.val*(al.2 i).val)/M.val=(al.2 i).val
      rw [Nat.add_mul_div_left _ _ M.pos,Nat.div_eq_of_lt (al.1 i).isLt,zero_add]
  right_inv a:=by
    funext i;apply Fin.ext
    exact Nat.mod_add_div (a i).val M.val

theorem actualOldNativeFineModeIndex432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(hOdd:L%2=1)
    (a:HistAlias M.val)(l:HistAlias L):
    actualPhysicalCenteredMeshIndex432 N (actualOldNativeFineModeIndexEquiv432 L hL hNM (a,l))=
      actualOldFineAliasIndex432 (M:=M) L (actualPhysicalCenteredMeshIndex432 M a) l:=by
  have hcenter:(N.val-1)/2=(M.val-1)/2+M.val*((L-1)/2):=by
    have hL':L=2*((L-1)/2)+1:=by omega
    have hm:0<M.val:=M.pos
    have hN':N.val=M.val+2*(M.val*((L-1)/2)):=by
      calc
        _=L*M.val:=hNM
        _=(2*((L-1)/2)+1)*M.val:=congrArg (fun x=>x*M.val) hL'
        _=_:=by ring
    have hdiv:(M.val-1+2*(M.val*((L-1)/2)))/2=(M.val-1)/2+M.val*((L-1)/2):=
      Nat.add_mul_div_left _ _ (by decide)
    omega
  funext i
  unfold actualPhysicalCenteredMeshIndex432 actualOldFineAliasIndex432
  change (((a i).val+M.val*(l i).val:ℕ):ℤ)-(((N.val-1)/2:ℕ):ℤ)=_
  rw [hcenter]
  push_cast
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFineModeIndexEquiv432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFineModeIndex432
