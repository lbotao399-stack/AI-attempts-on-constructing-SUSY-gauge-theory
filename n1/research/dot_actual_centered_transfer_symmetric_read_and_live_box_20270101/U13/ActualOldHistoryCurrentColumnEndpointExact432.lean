import ActualOldHistoryCurrentColumnPhysicalIncidence432

/-! Exact converse incidence of the actual current column.
A fine site is a smooth coarse root precisely when its
true residue is the centered base. Every allowed ordered
digit tuple therefore has one genuine coarse endpoint,
not merely a counting upper bound. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}(L k:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero L:=⟨by omega⟩
local notation "Choice"=>ActualFirstVariablePathChoice L (k+1)

def actualOldCurrentColumnCoarseQuotient432(x:Paper.Lattice N):Paper.Lattice M:=
  fun i=>((x i).val/L:ℕ)

theorem actualOldCurrentColumnSmoothRootRange432(x:Paper.Lattice N)
    (hCent:∀i:Fin 4,ZMod.castHom (show L∣N.val from ⟨M.val,hNM⟩) (ZMod L) (x i)=
      (((L-1)/2:ℕ):ZMod L)):
    actualSmoothRoot (N:=N)(M:=M) L (actualOldCurrentColumnCoarseQuotient432 L x)=x:=by
  funext i
  apply ZMod.val_injective
  have hx:(x i).val<N.val:=ZMod.val_lt _
  have hd:(x i).val/L<M.val:=Nat.div_lt_of_lt_mul (by simpa [hNM,mul_comm] using hx)
  have hc:(L-1)/2<L:=by omega
  have he:((x i).val:ZMod L)=(((L-1)/2:ℕ):ZMod L):=by
    simpa [ZMod.castHom_apply,ZMod.cast_eq_val] using hCent i
  have hm:(x i).val%L=(L-1)/2:=by
    have hh:=congrArg ZMod.val he
    simpa [ZMod.val_natCast,ZMod.val_natCast_of_lt hc] using hh
  have hv:L*((x i).val/L)+(L-1)/2=(x i).val:=by
    rw [←hm,Nat.mul_comm,Nat.div_add_mod]
  simp only [actualSmoothRoot,actualOldCurrentColumnCoarseQuotient432,ZMod.val_natCast_of_lt hd,hv,
    ZMod.natCast_zmod_val]

/-- Every genuine residue-fiber tuple has its unique true
coarse endpoint (with unchanged spin). -/
theorem actualOldCurrentColumnFineResidueEndpoint432(x:SpinSite N)(p:Choice)
    (hp:actualOldColumnOffsetResidue432 L (k+1) p.1=actualOldCurrentColumnRequiredResidue432 L hL hNM x.1):
    ∃!y:SpinSite M,actualOldCurrentColumnEndpointMatch432 L k x y p:=by
  let w:=actualOccupiedPaperRouteEnd x.1 (actualFirstVariableRoute L (k+1) p)
  let y:SpinSite M:=(actualOldCurrentColumnCoarseQuotient432 L w,x.2)
  have hCent:∀i:Fin 4,ZMod.castHom (show L∣N.val from ⟨M.val,hNM⟩) (ZMod L) (w i)=
      (((L-1)/2:ℕ):ZMod L):=by
    intro i
    unfold w
    rw [actualOldCurrentColumnEndLift432,map_add,map_intCast]
    have he:=congrFun hp i
    unfold actualOldColumnOffsetResidue432 actualOldCurrentColumnRequiredResidue432 at he
    rw [he]
    abel
  have hy:actualOldCurrentColumnEndpointMatch432 L k x y p:=
    ⟨(actualOldCurrentColumnSmoothRootRange432 L hL hNM w hCent).symm,rfl⟩
  refine ⟨y,hy,?_⟩
  intro q hq
  exact Prod.ext (actualOldFreeEndSmoothRootInjective432 L hL hNM (hq.1.symm.trans hy.1))
    (hq.2.symm.trans hy.2)

theorem actualOldCurrentColumnCoarseAllChoiceEndpoint432(y:SpinSite M)(p:Choice):
    ∃!x:SpinSite N,actualOldCurrentColumnEndpointMatch432 L k x y p:=by
  obtain ⟨z,hz,huniq⟩:=actualOldHistoryRouteEndSourceUnique432 (actualSmoothRoot L y.1)
    (actualFirstVariableRoute L (k+1) p)
  refine ⟨(z,y.2),⟨hz,rfl⟩,?_⟩
  intro x hx
  exact Prod.ext (huniq _ hx.1) hx.2

end
end Step17Source.Occupied.Marked
