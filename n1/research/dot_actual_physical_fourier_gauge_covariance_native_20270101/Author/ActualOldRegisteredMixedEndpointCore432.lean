import ActualOldNativeCenteredForestCoordinateCore432
import ActualOrdinaryPhysicalAliasOrthogonality432

/-! True native mixed-cell endpoint, using the actual original
balanced residue and old centered parent. No hard2 expansion. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851
variable {m:ℕ}
def registeredCellHit (p:NativeSite m)(z:LiftVector)(y:Site m):Prop:=
  ∀ i,p i+(z i:ZMod m)=toNativeSite y i

def registeredMixedDisplacement (L:ℕ)(r z:LiftVector):LiftVector:=
  fun i=>(L:ℤ)*z i-r i
end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

/-- The exact root displacement L z minus the true centered residue
ends at the actual coarse root whose parent is selected by z. -/
theorem actualOldRegisteredMixedEndpoint432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(x:Site N.val)(y:Site M.val)(z:LiftVector)
    (hHit:registeredCellHit (nativeCenteredParent step.L x) z y):
    endSigned x (canonicalRoute (registeredMixedDisplacement step.L
      (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z))=
      fineCenter step.L step.hL hNM y:=by
  apply siteCoordInjective
  intro i
  change actualOldNativeCoord432 (endSigned x (canonicalRoute _)) i=
    actualOldNativeCoord432 (fineCenter step.L step.hL hNM y) i
  rw [actualOldNativeCoordEndSigned432,canonicalRoute_net]
  let p:=physicalParent (m:=M.val) step.L x
  let r:=actualOldNativeCenteredOffset432 step.L x i
  have hr:actualCenteredMidResidue step.L (registeredResidue step.L step.hL x) i=r:=rfl
  rw [registeredMixedDisplacement,hr]
  have hx:=actualOldNativeRootOffset432 step.L step.hL hNM x i
  change actualOldNativeCoord432 (fineCenter step.L step.hL hNM p) i+(r:ZMod N.val)=
    actualOldNativeCoord432 x i at hx
  rw [←hx]
  have hp:((coord p i).val:ZMod M.val)=nativeCenteredParent step.L x i:=
    fromNativeSiteCoord (nativeCenteredParent step.L x) i
  have hhit:=hHit i
  rw [←hp] at hhit
  change ((coord p i).val:ZMod M.val)+(z i:ZMod M.val)=((coord y i).val:ZMod M.val) at hhit
  have hcast:((((coord p i).val:ℤ)+z i:ℤ):ZMod M.val)=(((coord y i).val:ℤ):ZMod M.val):=by
    push_cast
    exact hhit
  obtain ⟨d,hd⟩:((M.val:ℤ)∣((coord p i).val:ℤ)+z i-((coord y i).val:ℤ)):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast.symm
  have hdN:((N.val:ℤ)∣(step.L:ℤ)*(((coord p i).val:ℤ)+z i)-
      (step.L:ℤ)*((coord y i).val:ℤ)):=by
    refine ⟨d,?_⟩
    have hn:(N.val:ℤ)=(step.L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
    rw [hn]
    linear_combination (step.L:ℤ)*hd
  have hcastN:(((step.L:ℤ)*((coord y i).val:ℤ):ℤ):ZMod N.val)=
      (((step.L:ℤ)*(((coord p i).val:ℤ)+z i):ℤ):ZMod N.val):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdN
  unfold actualOldNativeCoord432
  rw [fineCenterCoord,fineCenterCoord]
  push_cast at hcastN ⊢
  linear_combination -hcastN

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRegisteredMixedEndpoint432
