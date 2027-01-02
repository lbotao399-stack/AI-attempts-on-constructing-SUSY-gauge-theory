import ActualFirstSignedPhysicalStoredRead432
import Step05ActualFirstCompoundCopyPlaquette432
import ActualOldNativeParentPathLipschitz432

/-! Reconstruct exact missing first signed physical parent path
radius. Uses actual hard odd-root collapse then real ordinary
centered parent. No false sign/parent commutation. Source candidate. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

/-- Signed affine site advance follows the actual permutation
of the axis; the negative case is at the oriented endpoint,
not lower positive stored link base. -/
theorem actualFirstSignedFineSiteAtUnitRebuilt432
    (h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice(N*2))(i:Fin 4):
    actualFirstSignedFineSiteAt432 N h center (x+Paper.unitStep i)=
      if h.2 i then actualFirstSignedFineSiteAt432 N h center x+Paper.unitStep (h.1 i)
      else actualFirstSignedFineSiteAt432 N h center x-Paper.unitStep (h.1 i):=by
  unfold actualFirstSignedFineSiteAt432
  rw [show x+Paper.unitStep i-Paper.fineSite center=
      (x-Paper.fineSite center)+Paper.unitStep i by abel,
    actualFirstSignedSiteAdd432,actualFirstSignedSiteStep432]
  by_cases hi:h.2 i <;> simp [hi,sub_eq_add_neg,add_assoc]

variable (L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
variable (hNM:N.val=L*M.val)

/-- Unsigned positive step through the original hard odd-root
native parent either stays or moves one MID link. Then actual
ordinary physical parent advances at most one final unit. -/
theorem actualFirstCompoundNativeAdvanceRadius432 (x:Site(N*2).val)(i:Fin 4):
    dist (compoundNativeParent N M L cutN (siteEquiv (N*2) cutF x))
      (compoundNativeParent N M L cutN (siteEquiv (N*2) cutF (advance x i)))≤1:=by
  classical
  change dist (nativeCenteredParent (m:=M.val) L (actualFirstHardNativeParent432 cutF cutN x))
    (nativeCenteredParent (m:=M.val) L (actualFirstHardNativeParent432 cutF cutN (advance x i)))≤1
  rw [actualFirstHardNativeParentStep432]
  split
  · exact actualOldNativeParentAdvanceDist432 L hNM _ i
  · simp

theorem actualFirstCompoundNativeRetreatRadius432 (x:Site(N*2).val)(i:Fin 4):
    dist (compoundNativeParent N M L cutN (siteEquiv (N*2) cutF x))
      (compoundNativeParent N M L cutN (siteEquiv (N*2) cutF (retreat x i)))≤1:=by
  have hh:=actualFirstCompoundNativeAdvanceRadius432 L cutF cutN hNM (retreat x i) i
  rw [advance_retreat,dist_comm] at hh
  exact hh

variable (h:ActualFirstSignedChannel432)
local notation "Ph"=>fun x=>compoundNativeParent N M L cutN
  (actualFirstSignedFineSiteAt432 N h (cutN+1) (siteEquiv (N*2) cutF x))

theorem actualFirstSignedPhysicalParentAdvanceRadius432(x:Site(N*2).val)(i:Fin 4):
    dist (Ph x) (Ph (advance x i))≤1:=by
  let y:=(siteEquiv (N*2) cutF).symm
    (actualFirstSignedFineSiteAt432 N h (cutN+1) (siteEquiv (N*2) cutF x))
  have hy:siteEquiv (N*2) cutF y=
      actualFirstSignedFineSiteAt432 N h (cutN+1) (siteEquiv (N*2) cutF x):=
    Equiv.apply_symm_apply _ _
  have he:=advance_equal (N*2) cutF x i
  have hn:siteEquiv (N*2) cutF (retreat y (h.1 i))=
      siteEquiv (N*2) cutF y-Paper.unitStep (h.1 i):=by
    have hh:=advance_equal (N*2) cutF (retreat y (h.1 i)) (h.1 i)
    rw [advance_retreat] at hh
    exact eq_sub_of_add_eq hh.symm
  change dist (compoundNativeParent N M L cutN
      (actualFirstSignedFineSiteAt432 N h (cutN+1) (siteEquiv (N*2) cutF x)))
      (compoundNativeParent N M L cutN
      (actualFirstSignedFineSiteAt432 N h (cutN+1) (siteEquiv (N*2) cutF (advance x i))))≤1
  rw [he,actualFirstSignedFineSiteAtUnitRebuilt432,←hy]
  by_cases hi:h.2 i
  · rw [if_pos hi,←advance_equal]
    exact actualFirstCompoundNativeAdvanceRadius432 L cutF cutN hNM y (h.1 i)
  · rw [if_neg hi,←hn]
    exact actualFirstCompoundNativeRetreatRadius432 L cutF cutN hNM y (h.1 i)

theorem actualFirstSignedPhysicalParentStepRadius432 (x:Site(N*2).val)(s:Step):
    dist (Ph x) (Ph (stepEnd x s))≤1:=by
  rcases s with i|i
  · exact actualFirstSignedPhysicalParentAdvanceRadius432 L cutF cutN hNM h x i
  · have hh:=actualFirstSignedPhysicalParentAdvanceRadius432 L cutF cutN hNM h (retreat x i) i
    rw [advance_retreat,dist_comm] at hh
    exact hh

/-- Exact signature consumed by original retained-ell/Mf and
selector-distance sources. This is a physical signed route
bound even on seams; no global hard-parent sign equivariance. -/
theorem actualFirstSignedPhysicalParentPathRadius432
    (x:Site(N*2).val)(p:List Step):
    dist (Ph x) (Ph (endSigned x p))≤(p.length:ℝ):=by
  induction p generalizing x with
  | nil=>simp [endSigned]
  | cons s p ih=>
    change dist (Ph x) (Ph (endSigned (stepEnd x s) p))≤_
    have hh:=dist_triangle (Ph x) (Ph (stepEnd x s)) (Ph (endSigned (stepEnd x s) p))
    exact hh.trans (by
      simp
      linarith [actualFirstSignedPhysicalParentStepRadius432 L cutF cutN hNM h x s,ih (stepEnd x s)])

end
end Step17Source.Occupied.HardTwo
