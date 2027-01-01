import ActualOldNativeWeakRectangleReadInside432
import ActualOldNativeWeakPhysicalGeometry432
import ActualOldNativeSelectorDistanceCore432
import ActualOldNativeFineCenterCore432

/-! Exact free rectangle covering a native output weak ball.
For lower-coordinate root q−D and side digits 0,…,2D+2,
every actual stored lower edge in radius D has its positive
successor within the same free lifted rectangle. The original
nearby actual coarse plaquette source is used only within
radius D+2. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def actualOldNativeWeakBallRoot432(q:XuGap.ActualFiniteSU2OverlapU01.Site n)(D:ℕ):
    XuGap.ActualFiniteSU2OverlapU01.Site n:=
  fromNativeSite (fun i=>toNativeSite q i-(D:ZMod n))

theorem actualOldNativeWeakBallRootCoord432(q:XuGap.ActualFiniteSU2OverlapU01.Site n)(D:ℕ)(i:Fin 4):
    toNativeSite (actualOldNativeWeakBallRoot432 q D) i=toNativeSite q i-(D:ZMod n):=
  fromNativeSiteCoord _ i

theorem actualOldNativeWeakRectangleSiteCoord432(P:ℕ)(root:XuGap.ActualFiniteSU2OverlapU01.Site n)
    (a:ActualOldNativeWeakRectangleDigits432 P)(i:Fin 4):
    toNativeSite (actualOldNativeWeakRectangleSite432 P root a) i=
      toNativeSite root i+((a i).val:ZMod n):=by
  unfold actualOldNativeWeakRectangleSite432 actualOldNativeWeakRectangleRoute432
  simpa [toNativeSite,actualOldNativeCoord432,canonicalRoute_net] using
    actualOldNativeCoordEndSigned432 root (canonicalRoute (fun i=>(a i).val)) i

theorem actualOldNativeWeakBallFitsRectangle432(q x:XuGap.ActualFiniteSU2OverlapU01.Site n)
    (D:ℕ)(hx:nativeSupDist (toNativeSite q) (toNativeSite x)≤D):
    ∃a:ActualOldNativeWeakRectangleDigits432 (2*D+2),
      actualOldNativeWeakRectangleSite432 (2*D+2) (actualOldNativeWeakBallRoot432 q D) a=x ∧
      ∀i:Fin 4,(a i).val<2*D+2:=by
  obtain ⟨z,hz,hR⟩:=nativeSupSpec (toNativeSite q) (toNativeSite x)
  have hZ(i:Fin 4):-(D:ℤ)≤z i∧z i≤(D:ℤ):=abs_le.mp ((hR i).trans (by exact_mod_cast hx))
  let a:ActualOldNativeWeakRectangleDigits432 (2*D+2):=fun i=>⟨(z i+(D:ℤ)).toNat,by
    have hi:=hZ i
    omega⟩
  refine ⟨a,?_,fun i=>by have hi:=hZ i;dsimp [a];omega⟩
  apply siteCoordInjective
  intro i
  change toNativeSite (actualOldNativeWeakRectangleSite432 (2*D+2) (actualOldNativeWeakBallRoot432 q D) a) i=
    toNativeSite x i
  rw [actualOldNativeWeakRectangleSiteCoord432,actualOldNativeWeakBallRootCoord432]
  have ha:((a i).val:ℤ)=z i+D:=by have hi:=hZ i;dsimp [a];omega
  have hh:=congrArg (fun t:ℤ=>(t:ZMod n)) ha
  push_cast at hh
  rw [hh]
  have hp:=congrFun hz i
  unfold torusShift at hp
  rw [←hp]
  ring

theorem actualOldNativeWeakRectangleWithinBall432(q:XuGap.ActualFiniteSU2OverlapU01.Site n)(D:ℕ)
    (a:ActualOldNativeWeakRectangleDigits432 (2*D+2)):
    nativeSupDist (toNativeSite q)
      (toNativeSite (actualOldNativeWeakRectangleSite432 (2*D+2) (actualOldNativeWeakBallRoot432 q D) a))≤D+2:=by
  classical
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨fun i=>(a i).val-(D:ℤ),?_,?_⟩
  · funext i
    rw [torusShift,actualOldNativeWeakRectangleSiteCoord432,actualOldNativeWeakBallRootCoord432]
    push_cast
    ring
  · intro i
    have h:=(a i).isLt
    change |((a i).val:ℤ)-(D:ℤ)|≤((D+2:ℕ):ℤ)
    exact abs_le.mpr ⟨by omega,by omega⟩

theorem actualOldNativeWeakCoarseBallFrame432(q:XuGap.ActualFiniteSU2OverlapU01.Site n)(D:ℕ)(hP:2*D+2<n)
    (U:Config n)(T:ℝ)(hT:0≤T)
    (hPlaquette:∀x:XuGap.ActualFiniteSU2OverlapU01.Site n,nativeSupDist (toNativeSite q) (toNativeSite x)≤D+2→
      ∀i j:Fin 4,chord (plaquetteGroup U x i j)≤T):
    let g:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 q D) U
    ∀e:Link n,nativeSupDist (toNativeSite q) (toNativeSite e.1)≤D→
      chord (actualOldLocalGaugeField432 g U e)≤6*T*(2*D+2):=by
  intro g e he
  obtain ⟨a,ha,hj⟩:=actualOldNativeWeakBallFitsRectangle432 q e.1 D he
  have hh:=actualOldNativeWeakRectangleGaugeFromActualPlaquettes432 (2*D+2) hP
    (actualOldNativeWeakBallRoot432 q D) U a e.2 (hj e.2) T hT
    (fun b i j=>hPlaquette _ (actualOldNativeWeakRectangleWithinBall432 q D b) i j)
  rw [ha] at hh
  simpa [g,Prod.eta] using hh

end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakCoarseBallFrame432
