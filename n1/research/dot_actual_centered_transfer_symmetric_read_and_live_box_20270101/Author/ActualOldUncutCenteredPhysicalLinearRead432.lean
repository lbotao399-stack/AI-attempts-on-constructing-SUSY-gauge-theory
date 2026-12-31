import ActualOldUncutPhysicalLinearSymbolTransfer432
import ActualOldOrdinaryUncutCenteredFlatLinearRows432
import ActualOrdinaryPhysicalCurlMesh432

/-! Actual centered coordinate read on the registered fine/coarse
native lattice. The fine c_L translation is part of the *same*
physical stationary Q branch. This is not the archival unshifted
siteEquiv. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldCenteredFineSiteRead432(L:ℕ)(cut:Paper.Lattice N)(x:Site N.val):
    actualCenteredFineCoord N L cut (siteEquiv N cut x)=
      toNativeSite x+fun _=>(((L-1)/2:ℕ):ZMod N.val):=by
  funext i
  rw [site_apply,finEquiv_cast]
  unfold actualCenteredFineCoord actualCenteredFineShift toNativeSite
  simp only [Pi.add_apply,Pi.sub_apply]
  abel

theorem actualOldCenteredCoarseSiteRead432(cut:Paper.Lattice M)(y:Site M.val):
    actualCenteredCoarseCoord M cut (siteEquiv M cut y)=toNativeSite y:=by
  funext i
  rw [site_apply,finEquiv_cast]
  unfold actualCenteredCoarseCoord actualCenteredCoarseShift toNativeSite
  simp only [Pi.sub_apply]
  abel

theorem actualOldCenteredFineWaveRead432(L:ℕ)(cut:Paper.Lattice N)
    (m:LiftVector)(x:Site N.val):
    actualPhysicalCenteredMeshWave432 N m (((L-1)/2:ℕ):ℤ)
      (actualCenteredFineCoord N L cut (siteEquiv N cut x))=
      actualOldNativePeriodicWave432 m x:=by
  rw [actualOldCenteredFineSiteRead432]
  let z:LiftVector:=fun _=>(((L-1)/2:ℕ):ℤ)
  have he:toNativeSite x+ (fun _=>(((L-1)/2:ℕ):ZMod N.val))=
      actualOrdinaryPeriodicLift (toNativeSite x) z:=by
    funext i; simp [z,actualOrdinaryPeriodicLift]
  rw [he,actualPhysicalCenteredMeshWaveShift432]
  unfold actualOldNativePeriodicWave432 actualPhysicalCenteredMeshWave432
  unfold dotLift
  push_cast
  rw [Finset.mul_sum,Complex.exp_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Complex.exp_add]
  congr 1
  unfold z
  push_cast
  ring

theorem actualOldCenteredCoarseWaveRead432(cut:Paper.Lattice M)(m:LiftVector)(y:Site M.val):
    actualPhysicalCenteredMeshWave432 M m 0
      (actualCenteredCoarseCoord M cut (siteEquiv M cut y))=
      actualOldNativePeriodicWave432 m y:=by rw [actualOldCenteredCoarseSiteRead432];rfl

theorem actualOldCenteredFineLiftEndpoint432(L:ℕ)(cut:Paper.Lattice N)
    (x:Site N.val)(z:LiftVector):
    actualCenteredFineCoord N L cut (siteEquiv N cut (endSigned x (canonicalRoute z)))=
      actualOrdinaryPeriodicLift (actualCenteredFineCoord N L cut (siteEquiv N cut x)) z:=by
  simp_rw [actualOldCenteredFineSiteRead432]
  rw [←actualOldCanonicalSiteNativeLift432 cut x z]
  funext i
  simp [actualOrdinaryPeriodicLift,add_assoc,add_comm,add_left_comm]

end
end Step17Source.Occupied.Marked
