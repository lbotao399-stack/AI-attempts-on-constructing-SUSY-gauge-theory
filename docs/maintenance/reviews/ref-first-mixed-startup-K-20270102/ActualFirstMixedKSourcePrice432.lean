import ActualFirstMixedHeldKResidue432
import ActualOldStartupReferenceDuhamelPreMass432

/-! Literal mixed-grid K all-output preprice before signed
word and assignment sums. No independent law factorization.
The same-level reference is unweighted h=1; eventual input
exterior radius rho is bounded by degree<=original word
length, preserving occurrence provenance. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open scoped Classical BigOperators
variable {N:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))][LinearOrder (Slot N.val)]
variable (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))

/-- Original complete Duhamel word mass, after its own whole
CAR, before summing other chosen words; output degree never
exceeds input word length. The max protects rho<1 as well. -/
def actualFirstMixedKReferenceRadiusPreMass432 (rho:ℝ)
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):ℝ:=
  ((actualOldSelectedDuhamelReadWordRoster432 R.regions J).map
    (fun u=>(max 1 rho)^u.term.2.length*actualOldStartupReferenceWordPreMass432 W u)).sum

/-- Full original raw scalar/body factor once, all reference
Duhamel and same-level Wick assignments before absolute
grouping. rawCut is the actual one touched-face product
computed from raw 2N owners by the mixed K client. -/
def actualFirstMixedKRadiusPreMass432 (rho:ℝ)(rawCut:ℂ)
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):ℝ:=
  ‖rawCut*Complex.exp R.compulsoryExponent.sum*
    (R.selectedDifferenceExponent.map (fun F=>Complex.exp F-1)).prod*R.originalDivisor‖*
  actualFirstMixedKReferenceRadiusPreMass432 W rho J R

end Step17Source.Occupied.Marked
