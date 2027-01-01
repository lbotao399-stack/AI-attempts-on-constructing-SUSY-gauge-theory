import B7ActualOldAffineCurrentWindowPhysicalRead432
import B7ActualOldOrdinaryNativeWindows432

/-! Literal original selected native own-window roster:
every structural matrix/mean column in the actual packet
is centered within the true doubled-midpoint window.
Inactive center included itself. This is a physical geometry
statement, not a new active Z coordinate or inverse.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSelectedGramWindowBinding851
noncomputable section
variable (N M:ℕ+)(L:ℕ){Seed:Type}[Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (2*N.val):=⟨by positivity⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "w"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
local notation "mid" q=>actualOldOrdinaryMidpoint432 N q.1
local notation "rad"=>actualOldOrdinaryWindowRadius432 L r

theorem actualOldAffineNativeWindowRosterMidpoint432(q q':Col)
    (h:q'∈actualOldAffineColumnWindowRoster432 w q):
    nativeSupDist (mid q) (mid q')≤rad:=by
  classical
  rcases Finset.mem_insert.mp h with he|hm
  · subst q'
    simpa [nativeSupSelf]
  · obtain ⟨i,hi,hh⟩:=Finset.mem_biUnion.mp hm
    have hloc:w.loc i=q:=(Finset.mem_filter.mp hi).2
    change nativeSupDist (mid q) (mid q')≤rad
    rw [←hloc]
    exact (Finset.mem_filter.mp (show q'∈actualOldOrdinaryMidpointWindow432 N rad i.val.1 from hh)).2

end
end Step17Source.Occupied.Marked
