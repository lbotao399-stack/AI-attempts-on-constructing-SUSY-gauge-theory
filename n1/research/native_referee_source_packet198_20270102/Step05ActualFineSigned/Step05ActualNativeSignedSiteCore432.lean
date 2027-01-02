import Step05ActualNativeFineClassicalUnified432
import Step05ActualNativePhysicalDescriptorCore432
import ActualOldNativeCenteredForestCoordinateCore432
import Step05ActualNativeLiftedBasisNoAlias432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable (N:ℕ+)
local instance signedCoreN : NeZero N.val:=⟨N.ne_zero⟩
theorem rawTopNativeRawCoordEq432(x:Site N.val)(k:Fin 4):
    rawTopOrdinaryNativeCoord432 N x k=actualOldNativeCoord432 x k:=by
  unfold rawTopOrdinaryNativeCoord432 actualOldNativeCoord432
  have h : ∀ (n:ℕ)[NeZero n](f:Fin n),ZMod.finEquiv n f=(f.val:ZMod n):=by
    intro n hn f
    cases n with
    | zero=>exact (NeZero.ne 0 rfl).elim
    | succ n=>rw [←ZMod.natCast_zmod_val (ZMod.finEquiv (n+1) f)];rfl
  exact h N.val (coord x k)

theorem rawTopNativeRawOfCoordInv432(x:RawTopOrdinaryCoordinate432 N)(j:Fin 4):
    actualOldNativeCoord432 (rawTopOrdinaryNativeOfCoord432 N x) j=x j:=by
  rw [←rawTopNativeRawCoordEq432]
  unfold rawTopOrdinaryNativeCoord432 rawTopOrdinaryNativeOfCoord432
  fin_cases j <;> simp [coord]

theorem rawTopNativeSignedSiteInjective432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432):
    Function.Injective (rawTopOrdinarySignedNativeSite432 N cut center h):=by
  intro x y hxy
  apply (actualOldNativeSiteEquiv432 N).injective
  funext i
  change actualOldNativeCoord432 x i=actualOldNativeCoord432 y i
  have he:=congrArg (fun z:Site N.val=>actualOldNativeCoord432 z (h.1 i)) hxy
  unfold rawTopOrdinarySignedNativeSite432 at he
  simp only [rawTopNativeRawOfCoordInv432,Equiv.symm_apply_apply,rawTopOrdinaryCutCoord432,
    rawTopNativeRawCoordEq432] at he
  by_cases hb:h.2 i
  · simp [hb] at he
    linear_combination he
  · simp [hb] at he
    exact he

def rawTopNativeSignedSiteEquiv432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432):Site N.val≃Site N.val:=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (rawTopNativeSignedSiteInjective432 N cut center h))


theorem rawTopNativeSignedSiteAdvance432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(x:Site N.val)(j:Fin 4):
    rawTopOrdinarySignedNativeSite432 N cut center h (advance x j)=
      if h.2 j then advance (rawTopOrdinarySignedNativeSite432 N cut center h x) (h.1 j)
      else retreat (rawTopOrdinarySignedNativeSite432 N cut center h x) (h.1 j):=by
  apply XuGap.ActualReplicaPlaquette851.siteCoordInjective
  intro k
  change actualOldNativeCoord432 _ k=actualOldNativeCoord432 _ k
  by_cases hs:h.2 j=true
  · rw [if_pos hs,actualOldNativeCoordAdvance432]
    unfold rawTopOrdinarySignedNativeSite432
    rw [rawTopNativeRawOfCoordInv432,rawTopNativeRawOfCoordInv432]
    unfold rawTopOrdinaryCutCoord432
    simp_rw [rawTopNativeRawCoordEq432,actualOldNativeCoordAdvance432]
    by_cases he:h.1 j=k
    · subst k
      simp [hs]
      ring
    · have hne:j≠h.1.symm k:=fun he'=>he (by simpa using congrArg h.1 he')
      simp [he,hne]
  · rw [if_neg hs,actualOldNativeCoordRetreat432]
    unfold rawTopOrdinarySignedNativeSite432
    rw [rawTopNativeRawOfCoordInv432,rawTopNativeRawOfCoordInv432]
    unfold rawTopOrdinaryCutCoord432
    simp_rw [rawTopNativeRawCoordEq432,actualOldNativeCoordAdvance432]
    by_cases he:h.1 j=k
    · subst k
      simp [hs]
      ring
    · have hne:j≠h.1.symm k:=fun he'=>he (by simpa using congrArg h.1 he')
      simp [he,hne]

theorem actualA0OriginalNativeCoordinateVal432{n:ℕ}[NeZero n](x:Site n)(k:Fin 4):
    (actualA0OriginalNativeSiteCoord432 x k).val=(coord x k).val:=by
  cases n with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ n=>rfl


variable {n:ℕ}[NeZero n]
theorem rawTopNativeLiftedNativeCoord432(z:LiftVector):
    toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=n) z)=(fun a=>(z a:ZMod n)):=by
  funext a
  change ((coord (rawTopNativePeriodizeLiftSite432 (n:=n) z) a).val:ZMod n)=_
  rw [←actualA0OriginalNativeCoordinateVal432, ZMod.natCast_zmod_val]
  exact congrFun (actualA0OriginalNativeCoordSite432 (fun a=>(z a:ZMod n))) a

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedSiteInjective432
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftedNativeCoord432
