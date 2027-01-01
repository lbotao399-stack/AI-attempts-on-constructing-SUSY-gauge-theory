import Step05ActualFirstMixedRawPathIntegerLift432
import OriginalActualRepairCompatiblePair851

/-! Exact endpoint of the actual registeredFirstMf raw mixed
route: actual odd hard root of the physical coarse target.
The true lifted integer displacement is preserved even when
periodic targets coincide. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualRepairCompatiblePair851
variable (N M:ℕ+)(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
  (cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstSiteEquivEndSignedInteger432
    (x:Site(N*2).val)(p:List Step)(i:Fin 4):
    siteEquiv (N*2) cutF (endSigned x p) i=
      siteEquiv (N*2) cutF x i+(signedNet p i:ZMod((N*2).val)):=by
  rw [site_apply,site_apply]
  have h:=actualOldNativeCoordEndSigned432 x p i
  unfold actualOldNativeCoord432 at h
  change _+cutF i+1=_+cutF i+1+_
  rw [show ZMod.finEquiv (N*2).val (coord (endSigned x p) i)=
      ((coord x i).val:ZMod((N*2).val))+(signedNet p i:ZMod((N*2).val)) by exact h]
  abel

theorem actualFirstRegisteredMixedRouteEndpoint432
    (x:Site(N*2).val)(q:Site M.val)(z:LiftVector)
    (hHit:registeredCellHit (nativeCenteredParent (m:=M.val) L
        ((siteEquiv N cutN).symm (hardMidParent N (siteEquiv (N*2) cutF x)))) z q):
    let px:=siteEquiv (N*2) cutF x
    let mid:Site N.val:=(siteEquiv N cutN).symm (hardMidParent N px)
    let r:=actualCenteredMidResidue L (registeredResidue L hL mid)
    let e:=registeredHardParity N px
    let route:=canonicalRoute (fun i=>2*registeredMixedDisplacement L r z i-((e i).val:ℤ))
    siteEquiv (N*2) cutF (endSigned x route)=
      Paper.fineSite (siteEquiv N cutN (fineCenter L hL hNM q)):=by
  intro px mid r e route
  funext i
  let u:ℤ:=(coord mid i).val
  let y:ℤ:=((coord mid i).val+(L-1)/2)/L
  let a:ℤ:=(coord q i).val
  let c:ℤ:=(cutN i).val+1
  have hm:u=(L:ℤ)*y+r i:=actualFirstMIDCenteredIntegerLift432 N L hL mid i
  have hhit:(y+z i:ZMod M.val)=(a:ZMod M.val):=by
    simpa [y,a,registeredCellHit,nativeCenteredParent,toNativeSite,Int.cast_natCast,Int.cast_add]
      using hHit i
  obtain ⟨w,hw⟩:(M.val:ℤ)∣a-(y+z i):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hhit
  have hmid:hardMidParent N px=siteEquiv N cutN mid:=by simp [mid]
  have hbase:px i=((2*(c+u)+1+((e i).val:ℤ)):ZMod((N*2).val)):=by
    have hh:hardCellSite N (hardMidParent N px) (hardCellOffset N px)=px:=
      (hardCellEquiv N).left_inv px
    rw [←congrFun hh i,hardCellSite,hmid,←actualFirstRegisteredHardParityOffset432]
    have hcoord:siteEquiv N cutN mid i=((c+u:ℤ):ZMod N.val):=by
      rw [site_apply]
      simp [c,u,Int.cast_add];ring
    rw [actualFirstFineSiteIntegerLift432 N _ i (c+u) hcoord]
    simp [e,Int.cast_add,Int.cast_natCast]
  have hroot:Paper.fineSite (siteEquiv N cutN (fineCenter L hL hNM q)) i=
      ((2*(c+(L:ℤ)*a)+1:ℤ):ZMod((N*2).val)):=by
    apply actualFirstFineSiteIntegerLift432
    rw [site_apply,fineCenterCoord]
    simp [a,c,Int.cast_add,Int.cast_mul,Int.cast_natCast];ring
  rw [actualFirstSiteEquivEndSignedInteger432 N cutF,canonicalRoute_net,hbase,hroot]
  change ((2*(c+u)+1+((e i).val:ℤ)):ZMod((N*2).val))+
      ((2*registeredMixedDisplacement L r z i-((e i).val:ℤ)):ZMod((N*2).val))=_
  rw [←Int.cast_add]
  have hsum:2*(c+u)+1+((e i).val:ℤ)+(2*registeredMixedDisplacement L r z i-((e i).val:ℤ))=
      2*(c+(L:ℤ)*(y+z i))+1:=by
    unfold registeredMixedDisplacement
    linarith
  rw [hsum]
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  refine ⟨w,?_⟩
  have hN:((N*2).val:ℤ)=2*(L:ℤ)*(M.val:ℤ):=by exact_mod_cast (by rw [show (N*2).val=2*N.val by omega,hNM];ring: (N*2).val=2*L*M.val)
  rw [hN]
  linarith

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRegisteredMixedRouteEndpoint432
