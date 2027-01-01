import Step05ActualFirstRegisteredMixedRouteEndpoint432
import ActualOldSignedPhysicalBoxReindex432

/-! Exact signed compound parent at the ORIGINAL odd raw
root of a true coarse target. This is a root statement,
not a false hard parent equivariance on arbitrary fine sites. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
variable (N M:ℕ+)(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstSignedCompoundRootParent432(h:ActualFirstSignedChannel432)(q:Site M.val):
    compoundNativeParent N M L cutN
      (actualFirstSignedFineSiteAt432 N h (cutN+1)
        (Paper.fineSite (siteEquiv N cutN (fineCenter L hL hNM q))))=
      actualOldSignedCoarseAnchor432 cutOut h q:=by
  classical
  funext j
  let i:=h.1.symm j
  let c:Fin 4→ℤ:=fun k=>(cutN k).val+1
  let a:ℤ:=(coord q i).val
  let b:ℤ:=if h.2 i then a else -a
  let x:=actualFirstSignedFineSiteAt432 N h (cutN+1)
    (Paper.fineSite (siteEquiv N cutN (fineCenter L hL hNM q)))
  have hcenter(k:Fin 4):(cutN+1) k=((c k:ℤ):ZMod N.val):=by
    simp [c,Int.cast_add]
  have hroot(k:Fin 4):siteEquiv N cutN (fineCenter L hL hNM q) k=
      ((c k+(L:ℤ)*(coord q k).val:ℤ):ZMod N.val):=by
    rw [site_apply,fineCenterCoord]
    simp [c,Int.cast_add,Int.cast_mul];ring
  have hx:x j=((2*(c j+(L:ℤ)*b)+1:ℤ):ZMod((N*2).val)):=by
    unfold x actualFirstSignedFineSiteAt432 actualFirstSignedSite432
    change Paper.fineSite (cutN+1) j+
      (if h.2 i then Paper.fineSite (siteEquiv N cutN (fineCenter L hL hNM q)) i-
        Paper.fineSite (cutN+1) i else
      -(Paper.fineSite (siteEquiv N cutN (fineCenter L hL hNM q)) i-
        Paper.fineSite (cutN+1) i))=_
    rw [actualFirstFineSiteIntegerLift432 N _ j (c j) (hcenter j),
        actualFirstFineSiteIntegerLift432 N _ i (c i+(L:ℤ)*(coord q i).val) (hroot i),
        actualFirstFineSiteIntegerLift432 N _ i (c i) (hcenter i)]
    by_cases hs:h.2 i <;> simp [b,hs,Int.cast_add,Int.cast_mul,Int.cast_neg] <;> ring
  have hp:=actualFirstHardParentIntegerLift432 N x j _ hx
  have hdiv:(2*(c j+(L:ℤ)*b)+1-1)/2=c j+(L:ℤ)*b:=by omega
  rw [hdiv] at hp
  let m:Site N.val:=(siteEquiv N cutN).symm (hardMidParent N x)
  have hm:toNativeSite m j=(((L:ℤ)*b):ZMod N.val):=by
    have he:=site_apply N cutN m j
    rw [Equiv.apply_symm_apply] at he
    rw [hp] at he
    unfold toNativeSite
    simp [c,Int.cast_add,Int.cast_mul] at he ⊢
    exact (add_right_cancel (show (ZMod.finEquiv N.val (coord m j))+(cutN j+1)=
      (((L:ℤ)*b):ZMod N.val)+(cutN j+1) by linarith)).symm.symm
  have hf:=actualFirstSoftParentIntegerLift432 N M L hL hNM m j _ hm
  have hLpos:0<(L:ℤ):=by exact_mod_cast hL
  have hh:0≤(((L-1)/2:ℕ):ℤ)∧(((L-1)/2:ℕ):ℤ)<(L:ℤ):=by
    constructor
    · positivity
    · exact_mod_cast (by omega: (L-1)/2<L)
  have hd:((L:ℤ)*b+(((L-1)/2:ℕ):ℤ))/(L:ℤ)=b:=by
    rw [add_comm,Int.add_mul_ediv_left _ _ hLpos.ne',Int.ediv_eq_zero_of_lt hh.1 hh.2,zero_add]
  rw [hd] at hf
  change nativeCenteredParent (m:=M.val) L m j=_
  rw [hf,actualOldSignedCoarseAnchor432,actualOldSignedNativeCoordRead432]
  by_cases hs:h.2 i <;> simp [actualOldNativeSignedCoord432,i,a,b,hs,toNativeSite]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedCompoundRootParent432
