import Step05ActualFirstCovarianceMidpointExterior432
import ActualOccupiedCenteredCellCoordinateChart432

/-! Actual raw fine coordinate residue arithmetic beneath original
compound physical midpoint. No new shortest path convention.
All shifts are literal native cut and actual hard odd-root
parent, then ordinary centered parent. Native replay pending. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeFaceSelectorBall851
variable (N M:ℕ+) (L:ℕ) (cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- Literal actual child offset u∈[0,2L−1]. -/
def actualFirstRawCompoundResidue432 (x:Paper.Lattice (N*2))(a:Fin 4):ℤ:=
  let v:Site N.val:=(siteEquiv N cutN).symm (hardMidParent N x)
  (2*(((coord v a).val+(L-1)/2)%L)+((x a).val+2*N.val-1)%2:ℕ)

def actualFirstRawCompoundOrigin432 (a:Fin 4):ℤ:=
  2*((cutN a).val:ℤ)+3-2*((L-1)/2:ℕ)

theorem actualFirstRawCompoundResidueBound432 (hL:0<L)
    (x:Paper.Lattice (N*2))(a:Fin 4):
    0≤actualFirstRawCompoundResidue432 N L cutN x a ∧
      actualFirstRawCompoundResidue432 N L cutN x a≤2*(L:ℤ)-1:=by
  unfold actualFirstRawCompoundResidue432
  dsimp
  have h1:=Nat.mod_lt ((coord ((siteEquiv N cutN).symm (hardMidParent N x)) a).val+(L-1)/2) hL
  have h2:=Nat.mod_lt ((x a).val+2*N.val-1) (by decide : 0<2)
  omega

/-- Physical raw coordinate expressed as true final parent and
literal complete child offset, modulo actual raw hard-fine period.
Derive from two original integer quotient/remainder identities
and native physical cut translation, not tree axis choice. -/
theorem actualFirstRawCompoundResidueCoord432 (hL:0<L)(hNM:N.val=L*M.val)
    (x:Paper.Lattice (N*2))(a:Fin 4):
    x a=
      ((actualFirstRawCompoundOrigin432 N L cutN a+
        2*(L:ℤ)*((compoundNativeParent N M L cutN x a).val:ℤ)+
        actualFirstRawCompoundResidue432 N L cutN x a:ℤ):ZMod (N*2).val):=by
  classical
  let v:Site N.val:=(siteEquiv N cutN).symm (hardMidParent N x)
  let b:ℕ:=(coord v a).val
  let h:ℕ:=(L-1)/2
  let t:ℕ:=(x a).val+2*N.val-1
  let k:ℕ:=t/2
  let q:ℕ:=(b+h)/L
  have hHard: (k:ZMod N.val)=(b:ZMod N.val)+cutN a+1:=by
    have hv:siteEquiv N cutN v=hardMidParent N x:=Equiv.apply_symm_apply _ _
    have he:=congrFun hv a
    rw [site_apply,finEquiv_cast] at he
    exact he.symm
  have hHardInt:((k:ℤ):ZMod N.val)=
      (((b:ℤ)+((cutN a).val:ℤ)+1:ℤ):ZMod N.val):=by
    simpa [Int.cast_add,ZMod.natCast_zmod_val] using hHard
  obtain ⟨z,hz⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hHardInt
  have hp:(compoundNativeParent N M L cutN x a).val=q%M.val:=by
    simp [compoundNativeParent,nativeCenteredParent,v,b,h,q]
  have hq:=Nat.mod_add_div q M.val
  have hsoft:=Nat.mod_add_div (b+h) L
  have hraw:=Nat.mod_add_div t 2
  have hpos:=N.pos
  have hx:(x a).val+2*N.val-1+1=(x a).val+2*N.val:=by omega
  have hw:(N*2).val=2*N.val:=by change N.val*2=2*N.val;omega
  have hdvd:((N*2).val:ℤ)∣
      ((x a).val:ℤ)-(actualFirstRawCompoundOrigin432 N L cutN a+
        2*(L:ℤ)*((compoundNativeParent N M L cutN x a).val:ℤ)+
        actualFirstRawCompoundResidue432 N L cutN x a):=by
    refine ⟨z+((q/M.val:ℕ):ℤ)-1,?_⟩
    have hhq:((q%M.val:ℕ):ℤ)+(M.val:ℤ)*((q/M.val:ℕ):ℤ)=(q:ℤ):=by exact_mod_cast hq
    have hhs:(((b+h)%L:ℕ):ℤ)+(L:ℤ)*(q:ℤ)=(b:ℤ)+(h:ℤ):=by exact_mod_cast hsoft
    have hhr:((t%2:ℕ):ℤ)+2*(k:ℤ)=(t:ℤ):=by exact_mod_cast hraw
    have hht:(t:ℤ)+1=((x a).val:ℤ)+2*(N.val:ℤ):=by exact_mod_cast hx
    have hhNM:(N.val:ℤ)=(L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
    rw [hp,hw]
    unfold actualFirstRawCompoundOrigin432 actualFirstRawCompoundResidue432
    dsimp [v,b,h,t,q,k] at *
    push_cast at *
    nlinarith [hhq,hhs,hhr,hht,hz,hhNM]
  have he:(((x a).val:ℤ):ZMod (N*2).val)=
      ((actualFirstRawCompoundOrigin432 N L cutN a+
        2*(L:ℤ)*((compoundNativeParent N M L cutN x a).val:ℤ)+
        actualFirstRawCompoundResidue432 N L cutN x a:ℤ):ZMod (N*2).val):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdvd
  simpa [ZMod.natCast_zmod_val] using he

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRawCompoundResidueCoord432
