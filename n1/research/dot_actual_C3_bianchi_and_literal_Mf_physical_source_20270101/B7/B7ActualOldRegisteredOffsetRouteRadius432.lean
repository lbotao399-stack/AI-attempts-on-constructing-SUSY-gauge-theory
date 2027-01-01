import B7ActualOldSelectorPotentialPhysicalRadius432
import ActualOldRegisteredStructuralPathReads432

/-! Actual finite offset transport seed reads: literal full
same-level or mixed bounded lift labels with physical cut
and true endpoint guard. Every actual ordered stored read
lies inside route length R; centered mixed coarse anchor
lies at L-scaled physical distance ≤R+L. No numerical
coefficient or selected zero pruning. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeH2OwnerJoin851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualRepairPathCompatibility851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "NS"=>XuGap.ActualFiniteSU2OverlapU01.Site n
local notation "MS"=>XuGap.ActualFiniteSU2OverlapU01.Site m

theorem actualOldStoredRouteReadEq432(x:NS)(p:List Step):
    actualRouteReads x p=routeStoredLinks x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    cases s <;> simp [actualRouteReads,routeStoredLinks,routeStoredLink,ih]

theorem actualOldSameLevelEntryReadRadius432(R:ℕ)(x y:NS)(e:Link n)
    (he:e∈actualOldSameLevelEntryReads432 R x y):
    nativeSupDist (toNativeSite x) (toNativeSite e.1)≤R∧
    nativeSupDist (toNativeSite x) (toNativeSite (advance e.1 e.2))≤R:=by
  classical
  obtain ⟨u,hu,he'⟩:=Finset.mem_biUnion.mp he
  let p:=canonicalRoute (boundedLiftVector R u)
  by_cases hp:p.length≤R∧endSigned x p=y
  · have he0:e∈actualRouteReads x p:=by simpa [p,hp] using he'
    rw [actualOldStoredRouteReadEq432] at he0
    obtain ⟨h1,h2⟩:=actualOldNativeRouteStoredReadRadius432 x p e he0
    exact ⟨h1.trans hp.1,h2.trans hp.1⟩
  · simp [p,hp] at he'

theorem actualOldMixedEntryReadRadius432(step:ActualOrdinaryHistoryStep)(R:ℕ)
    (x:NS)(y:MS)(e:Link n)(he:e∈actualOldMixedEntryReads432 step R x y):
    nativeSupDist (toNativeSite x) (toNativeSite e.1)≤R∧
    nativeSupDist (toNativeSite x) (toNativeSite (advance e.1 e.2))≤R:=by
  classical
  obtain ⟨u,hu,he'⟩:=Finset.mem_biUnion.mp he
  let z:=boundedLiftVector R u
  let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
  let p:=canonicalRoute (registeredMixedDisplacement step.L r z)
  by_cases hp:registeredCellHit (nativeCenteredParent step.L x) z y ∧ p.length≤R
  · have he0:e∈actualRouteReads x p:=by simpa [z,r,p,hp] using he'
    rw [actualOldStoredRouteReadEq432] at he0
    obtain ⟨h1,h2⟩:=actualOldNativeRouteStoredReadRadius432 x p e he0
    exact ⟨h1.trans hp.2,h2.trans hp.2⟩
  · simp [z,r,p,hp] at he'

/-- Centered residue is bounded by L in true lift, even
at periodic seam. This is the original Lz−r path,
not an unshifted parent or minimal torus displacement. -/
theorem actualOldMixedResidueRadius432(L:ℕ)(r:MidResidue L)(i:Fin 4):
    |actualCenteredMidResidue L r i|≤(L:ℤ):=by
  unfold actualCenteredMidResidue
  have h1:(r i).val<L:=(r i).isLt
  have h2:(L-1)/2≤L:=by omega
  exact abs_le.mpr (by constructor <;> omega)

theorem actualOldMixedPossibleParentRadius432(step:ActualOrdinaryHistoryStep)(R:ℕ)
    (x:NS)(y:MS)(h:actualOldMixedPossible432 step R x y):
    step.L*nativeSupDist (nativeCenteredParent step.L x) (toNativeSite y)≤R+step.L:=by
  classical
  obtain ⟨u,hhit,hcut⟩:=h
  let z:=boundedLiftVector R u
  let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
  have h1:∀i:Fin 4,|((step.L:ℤ)*z i-r i)|≤(R:ℤ):=by
    intro i
    rw [canonicalRoute_length] at hcut
    have h:=Finset.single_le_sum (fun j _=>Nat.zero_le
      ((registeredMixedDisplacement step.L r z j).natAbs)) (Finset.mem_univ i)
    rw [←Int.natCast_natAbs]
    exact_mod_cast h.trans hcut
  have h2:∀i:Fin 4,(step.L:ℤ)*|z i|≤(R:ℤ)+step.L:=by
    intro i
    have hr:=actualOldMixedResidueRadius432 step.L (registeredResidue step.L step.hL x) i
    have ht:=abs_add ((step.L:ℤ)*z i-r i) (r i)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤step.L)] at ht
    exact ht.trans (add_le_add (h1 i) hr)
  have h3:∀i:Fin 4,step.L*(z i).natAbs≤R+step.L:=by
    intro i
    exact_mod_cast (by simpa [Int.natCast_natAbs] using h2 i : (step.L:ℤ)*((z i).natAbs:ℤ)≤(R:ℤ)+step.L)
  have h4:∀i:Fin 4,|z i|≤( (R+step.L)/step.L:ℕ):=by
    intro i
    rw [←Int.natCast_natAbs]
    exact_mod_cast (Nat.le_div_iff_mul_le step.hL).mpr (by simpa [mul_comm] using h3 i)
  have hd:nativeSupDist (nativeCenteredParent step.L x) (toNativeSite y)≤(R+step.L)/step.L:=by
    apply Nat.find_min' (existsRadius _ _)
    exact ⟨z,funext hhit,h4⟩
  exact (Nat.mul_le_mul_left step.L hd).trans (Nat.mul_div_le _ _)

end
end Step17Source.Occupied.Marked
