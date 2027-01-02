import ActualIntrinsicHeldClassLiftReplayJan02
import ActualCorrectedCurrentProfilesJan02
import B7ActualOldOptionalDefaultOutsideB432

/-! Actual original optional hard profile, same physical
rawHard list (including test-only reads) and active bits.
The twice broad radius and whole three-color held coordinate
are the literal original functions. No generic magnitude
comparison, no new profile. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I J RR:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (B:ActualOrdinaryHeldPhysicalCoordinates N J RR)
variable (j:B.used↪A.used)
variable (hloc:∀i,(A.w.loc (j i).val)=(B.w.loc i.val))
variable (z:A.used→ℝ)(u:B.used→ℝ)
variable (hZ:∀i,z (j i)=u i)
variable (hy:A.y=B.y)
variable (active active':Link N.val→Bool)(rawHard:Finset (Link N.val))
variable (hActive:∀e∈rawHard,active e=active' e)
variable (hColors:∀e∈rawHard,active e=true→∀c:Fin 3,
  (e,c)∈Set.range A.w.loc↔(e,c)∈Set.range B.w.loc)
variable (hUsed:∀e∈rawHard,active e=true→∀i:J,(B.w.loc i).1=e→i∈B.used)
variable (hMean:∀e∈rawHard,active e=true→∀i:B.used,(B.w.loc i.val).1=e→
  A.w.mean A.rows (j i).val=B.w.mean B.rows i.val)

theorem actualIntrinsicCurrentHardClassLiftReplayJan02
    (χ:ℝ→ℝ)(cchart t:ℝ):
    actualCorrectedHardReadProfileJan02 A χ cchart t active rawHard z=
      actualCorrectedHardReadProfileJan02 B χ cchart t active' rawHard u:=by
  classical
  unfold actualCorrectedHardReadProfileJan02
  have hf:rawHard.filter (fun e=>active e=true)=rawHard.filter (fun e=>active' e=true):=by
    ext e
    simp only [Finset.mem_filter]
    exact and_congr_right fun he=>by rw [hActive e he]
  rw [←hf]
  apply Finset.prod_congr rfl
  intro e he
  have hr:=Finset.mem_filter.mp he
  unfold actualCorrectedHardLinkProfileJan02
  congr 1
  change actualOldOccupiedHeldPhysicalRadius432 A z e=actualOldOccupiedHeldPhysicalRadius432 B u e
  exact actualIntrinsicHeldRadiusClassLiftReplayJan02 A B j hloc z u hZ hy e
    (hColors e hr.1 hr.2) (hUsed e hr.1 hr.2) (hMean e hr.1 hr.2)
end
end Step17Source.Occupied.Marked
