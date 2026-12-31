import Step05ActualFirstRawCompoundResidue432

/-! Genuine actual doubled raw midpoint exterior source: native
coarse minimizing lift, actual residue offsets, exact period fit.
No newly chosen path label for transport; only a distance witness. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero ((N*2)*2).val:=⟨((N*2)*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem actualFirstRawMidpointParentBound432
    (hL:0<L)(hNM:N.val=L*M.val):
    ActualFirstMidpointParentBound432 N M L cutN:=by
  intro i j
  let x:=i.1.1
  let y:=j.1.1
  let p:=compoundNativeParent N M L cutN x
  let q:=compoundNativeParent N M L cutN y
  let D:=nativeSupDist p q
  obtain ⟨z,hz,hbound⟩:=nativeSupSpec p q
  let u:=actualFirstRawCompoundResidue432 N L cutN x
  let v:=actualFirstRawCompoundResidue432 N L cutN y
  let w:Fin 4→ℤ:=fun a=>4*(L:ℤ)*z a+2*(v a-u a)+
    (if a=j.1.2 then 1 else 0)-(if a=i.1.2 then 1 else 0)
  have hw:∀a,|w a|≤(4*L*(D+1):ℕ):=by
    intro a
    have hu:=actualFirstRawCompoundResidueBound432 N L cutN hL x a
    have hv:=actualFirstRawCompoundResidueBound432 N L cutN hL y a
    have hZ:=abs_le.mp (hbound a)
    unfold w
    split_ifs <;> apply abs_le.mpr <;> push_cast <;> nlinarith
  have hshift:torusShift (fineMidpoint N i.1) w=fineMidpoint N j.1:=by
    funext a
    have hpq:=congrFun hz a
    change p a+(z a:ZMod M.val)=q a at hpq
    have hqInt:((q a).val:ZMod M.val)=
      (((p a).val:ℤ)+z a:ℤ):ZMod M.val:=by
      simpa [Int.cast_add,ZMod.natCast_zmod_val] using hpq.symm
    obtain ⟨c,hc⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub
      ((q a).val:ℤ) (((p a).val:ℤ)+z a) M.val).mp (by exact_mod_cast hqInt)
    have hxi:=actualFirstRawCompoundResidueCoord432 N M L cutN hL hNM x a
    have hyi:=actualFirstRawCompoundResidueCoord432 N M L cutN hL hNM y a
    have hxi':(((x a).val:ℤ):ZMod (N*2).val)=
        ((actualFirstRawCompoundOrigin432 N L cutN a+2*(L:ℤ)*((p a).val:ℤ)+u a:ℤ):ZMod (N*2).val):=by
      simpa [p,u,ZMod.natCast_zmod_val] using hxi
    have hyi':(((y a).val:ℤ):ZMod (N*2).val)=
        ((actualFirstRawCompoundOrigin432 N L cutN a+2*(L:ℤ)*((q a).val:ℤ)+v a:ℤ):ZMod (N*2).val):=by
      simpa [q,v,ZMod.natCast_zmod_val] using hyi
    obtain ⟨s,hs⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hxi'
    obtain ⟨t,ht⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hyi'
    have hN2:(N*2).val=2*N.val:=by change N.val*2=2*N.val;omega
    have hN4:((N*2)*2).val=4*N.val:=by change N.val*2*2=4*N.val;omega
    have hNM' : (N.val:ℤ)=(L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
    have hdiv:(((N*2)*2).val:ℤ)∣
      (2*((y a).val:ℤ)+(if a=j.1.2 then 1 else 0))-
      (2*((x a).val:ℤ)+(if a=i.1.2 then 1 else 0)+w a):=by
      refine ⟨c+t-s,?_⟩
      rw [hN4]
      rw [hN2] at hs ht
      unfold w
      push_cast at *
      nlinarith [hc,hs,ht,hNM']
    have he:((2*((y a).val:ℤ)+(if a=j.1.2 then 1 else 0):ℤ):ZMod ((N*2)*2).val)=
      ((2*((x a).val:ℤ)+(if a=i.1.2 then 1 else 0)+w a:ℤ):ZMod ((N*2)*2).val):=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdiv
    unfold torusShift fineMidpoint
    change ((2*(x a).val+(if a=i.1.2 then 1 else 0):ℕ):ZMod ((N*2)*2).val)+
      (w a:ZMod ((N*2)*2).val)=
      ((2*(y a).val+(if a=j.1.2 then 1 else 0):ℕ):ZMod ((N*2)*2).val)
    push_cast at he ⊢
    exact he.symm
  have hm:nativeSupDist (fineMidpoint N i.1) (fineMidpoint N j.1)≤4*L*(D+1):=by
    unfold nativeSupDist
    exact Nat.find_min' _ ⟨w,hshift,hw⟩
  change (nativeSupDist (fineMidpoint N i.1) (fineMidpoint N j.1):ℝ)≤
    4*(L:ℝ)*((D:ℝ)+1)
  exact_mod_cast hm

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawMidpointParentBound432
