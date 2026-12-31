import ActualOldHistoryCurrentColumnRouteLift432

/-! Actual mixed current smooth column complete endpoint
incidence before numerical chart: true fixed fine endpoint
restricts box tuples to one residue fiber, and fixed coarse
endpoint allows every tuple with unique fine source.
Spin is diagonal. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}(L k:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero L:=⟨by omega⟩
local notation "Choice"=>ActualFirstVariablePathChoice L (k+1)

def actualOldCurrentColumnRequiredResidue432(x:Paper.Lattice N):Fin 4→ZMod L:=
  fun i=>(((L-1)/2:ℕ):ZMod L)-ZMod.castHom (show L∣N.val from ⟨M.val,hNM⟩) (ZMod L) (x i)

def actualOldCurrentColumnEndpointMatch432(x:SpinSite N)(y:SpinSite M)(p:Choice):Prop:=
  actualOccupiedPaperRouteEnd x.1 (actualFirstVariableRoute L (k+1) p)=actualSmoothRoot L y.1 ∧x.2=y.2

theorem actualOldCurrentColumnEndpointResidue432(x:SpinSite N)(y:SpinSite M)(p:Choice)
    (h:actualOldCurrentColumnEndpointMatch432 L k x y p):
    actualOldColumnOffsetResidue432 L (k+1) p.1=actualOldCurrentColumnRequiredResidue432 L hL hNM x.1:=by
  funext i
  have he:=congrFun h.1 i
  rw [actualOldCurrentColumnEndLift432] at he
  let f:=ZMod.castHom (show L∣N.val from ⟨M.val,hNM⟩) (ZMod L)
  have hh:=congrArg f he
  have hzero:(L:ZMod L)=0:=by simp
  simp only [map_add,map_intCast,actualSmoothRoot,map_natCast,Nat.cast_add,Nat.cast_mul,hzero,zero_mul,zero_add] at hh
  unfold actualOldColumnOffsetResidue432 actualOldCurrentColumnRequiredResidue432
  exact eq_sub_of_add_eq (by simpa [add_comm] using hh)

theorem actualOldCurrentColumnFineRowCard432(x:SpinSite N):
    ((Finset.univ:Finset (SpinSite M×Choice)).filter
      (fun p=>actualOldCurrentColumnEndpointMatch432 L k x p.1 p.2)).card≤24*L^(4*k):=by
  classical
  let z:=actualOldCurrentColumnRequiredResidue432 L hL hNM x.1
  let S:Finset(SpinSite M×Choice):=Finset.univ.filter fun p=>actualOldCurrentColumnEndpointMatch432 L k x p.1 p.2
  let R:Finset Choice:=Finset.univ.filter fun p=>actualOldColumnOffsetResidue432 L (k+1) p.1=z
  have hmap:Set.MapsTo Prod.snd ↑S ↑R:=by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldCurrentColumnEndpointResidue432 L k hL hNM x p.1 p.2
      (Finset.mem_filter.mp hp).2⟩
  have hinj:Set.InjOn Prod.snd ↑S:=by
    intro p hp q hq h
    have hp':= (Finset.mem_filter.mp hp).2
    have hq':= (Finset.mem_filter.mp hq).2
    have he:actualSmoothRoot L p.1.1=actualSmoothRoot L q.1.1:=by rw [←hp'.1,←hq'.1,h]
    exact Prod.ext (Prod.ext (actualOldFreeEndSmoothRootInjective432 L hL hNM he)
      (hp'.2.symm.trans hq'.2)) h
  have hcard:S.card≤R.card:=Finset.card_le_card_of_injOn Prod.snd hmap hinj
  have hR:R.card=24*L^(4*k):=by
    rw [←Fintype.card_coe R]
    let E: R≃({d:ActualFirstVariableOffsetChoice L (k+1)//
      actualOldColumnOffsetResidue432 L (k+1) d=z}×Equiv.Perm (Fin 4)):=
      {toFun:=fun p=>⟨⟨p.val.1,(Finset.mem_filter.mp p.property).2⟩,p.val.2⟩
       invFun:=fun p=>⟨(p.1.val,p.2),Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.1.property⟩⟩
       left_inv:=by intro p;cases p;rfl
       right_inv:=by intro p;cases p;rfl}
    rw [Fintype.card_congr E,Fintype.card_prod,actualOldColumnResidueFiberCard432 L k hL z]
    norm_num [Fintype.card_perm,mul_comm]
  exact hcard.trans_eq hR

theorem actualOldCurrentColumnCoarseColumnCard432(y:SpinSite M):
    ((Finset.univ:Finset (SpinSite N×Choice)).filter
      (fun p=>actualOldCurrentColumnEndpointMatch432 L k p.1 y p.2)).card≤24*L^(4*(k+1)):=by
  classical
  let S:Finset(SpinSite N×Choice):=Finset.univ.filter fun p=>actualOldCurrentColumnEndpointMatch432 L k p.1 y p.2
  have hinj:Set.InjOn Prod.snd ↑S:=by
    intro p hp q hq h
    have hp':=(Finset.mem_filter.mp hp).2
    have hq':=(Finset.mem_filter.mp hq).2
    obtain ⟨x,hx,huniq⟩:=actualOldHistoryRouteEndSourceUnique432 (actualSmoothRoot L y.1)
      (actualFirstVariableRoute L (k+1) p.2)
    rw [←h] at hq'
    exact Prod.ext (Prod.ext ((huniq _ hp'.1).trans (huniq _ hq'.1).symm)
      (hp'.2.trans hq'.2.symm)) h
  simpa [S,ActualFirstVariablePathChoice,ActualFirstVariableOffsetChoice,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_perm,←pow_mul,mul_comm] using
      (Finset.card_le_card_of_injOn Prod.snd (fun _ _=>Finset.mem_univ _) hinj)

end
end Step17Source.Occupied.Marked
