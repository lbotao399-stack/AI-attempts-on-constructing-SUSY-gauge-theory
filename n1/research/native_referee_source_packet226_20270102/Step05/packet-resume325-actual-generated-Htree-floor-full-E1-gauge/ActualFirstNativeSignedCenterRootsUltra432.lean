import ActualFirstNativeSignedMIDGradientUltra432
import ActualFirstPermittedGeneratedNativeForest432
import ActualFirstNativeHtreeKernelUltra432

/-! True original hard+soft root grid is preserved by signed coordinate
channels, checked through integer lifts, not periodic affine momentum.
Every such point is exactly a root of the generated permitted forest. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
noncomputable section
variable (N M:ℕ+)(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstNativeSignedFineCenter432(h:ActualFirstSignedChannel432)(x:Site M.val):
    actualOldNativeSignedPhysicalSite432 h (fineCenter L hL hNM x)=
      fineCenter L hL hNM (actualOldNativeSignedPhysicalSite432 h x):=by
  obtain ⟨y,rfl⟩:=actualFirstNativePeriodizeLiftSurj432 x
  rw [actualFirstNativeFineCenterAffineLift432 N M L hL hNM,
    actualFirstAffineSignedNativeSite432,actualFirstAffineSignedNativeSite432,
    actualFirstNativeFineCenterAffineLift432 N M L hL hNM]
  congr 1
  funext j
  simp [actualFirstAffineSignedLift432,mul_left_comm]

theorem actualFirstNativeGeneratedRootFixed432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)(y:Site M.val):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    let x:=actualFirstNativeHardRoot432 N cutF cutN (fineCenter L hL hNM y)
    F.root x=x:=by
  let x:=actualFirstNativeHardRoot432 N cutF cutN (fineCenter L hL hNM y)
  change (actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag).root x=x
  rw [actualFirstPermittedGeneratedNativeRoot432]
  have hp:compoundNativeParent N M L cutN (siteEquiv (N*2) cutF x)=(fun j=>(coord y j).val:Paper.Lattice M):=by
    unfold x actualFirstNativeHardRoot432
    rw [Equiv.apply_symm_apply]
    exact actualFirstCompoundParentNativeRoot432 N M L hL hNM cutN y
  rw [hp]
  have hsite:fromNativeSite (fun j=>(coord y j).val:Paper.Lattice M)=y:=by
    apply siteCoordInjective
    intro j
    rw [fromNativeSiteCoord]
  rw [hsite]
  rfl

theorem actualFirstNativeGeneratedSignedRootFixed432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)(h:ActualFirstSignedChannel432)(y:Site M.val):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    let x:=actualFirstNativeHardRoot432 N cutF cutN (actualOldNativeSignedPhysicalSite432 h (fineCenter L hL hNM y))
    F.root x=x:=by
  dsimp only
  rw [actualFirstNativeSignedFineCenter432 N M L hL hNM]
  exact actualFirstNativeGeneratedRootFixed432 N M L hL hNM cutF cutN hardTag midTag _
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeSignedFineCenter432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeGeneratedSignedRootFixed432
