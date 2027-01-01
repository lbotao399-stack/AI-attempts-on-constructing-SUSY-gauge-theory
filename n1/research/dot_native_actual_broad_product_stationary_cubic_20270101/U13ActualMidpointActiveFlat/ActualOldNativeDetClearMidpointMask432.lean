import ActualOldNativeRatioMidpointInteriorRadius432
import ActualOldNativeSameTagEmptyFlatGram432
import ActualOldNativeDetWindowColorEquiv432
import ActualOldNativeParentPathLipschitzRebound432
/-! On the actual original determinant midpoint principal window,
a link whose physical parent is clear of every true selected seed
by 11r has no frozen column there. Both actual endpoints are used.
The current active mask equals the literal same-tag empty flat mask
on the actual window, not a new whole-lattice selection. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(r:ℝ)(hr:200≤r)
variable (sites:Seed→Finset (NativeSite M.val))(tree:Link N.val→Bool)
local notation "par" => nativeCenteredParent (m:=M.val) L
local notation "Col" => Link N.val×Fin 3

include hL hNM hr in
theorem actualOldNativeDetClearMidpointEndpoints432(e q:Link N.val)(c d:Fin 3)
    (hq:(q,c)∈actualOldNativeDetWindowPatch432 L r (e,d))
    (hclear:∀z:Seed,∀y∈sites z,11*r<dist (par e.1) y)
    (z:Seed)(y:NativeSite M.val)(hy:y∈sites z):
    10*r<dist (par q.1) y∧10*r<dist (par (advance q.1 q.2)) y:=by
  have hq':(q,c)∈actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 L r) e:=hq
  have hdist:=actualOldNativeOwnWindowInterior432 N M L hL hNM r (by linarith) (e,d) (q,c) hq'
  change dist (par e.1) (par q.1)≤r/10+2 at hdist
  have ha:=actualOldNativeParentAdvanceDist432 L hNM q.1 q.2
  have h1:=dist_triangle (par e.1) (par q.1) y
  have h2:=dist_triangle (par q.1) (par (advance q.1 q.2)) y
  constructor <;> linarith [hclear z y hy]

include hL hNM hr in
theorem actualOldNativeDetClearMidpointFrozenFalse432(e q:Link N.val)(c d:Fin 3)
    (hq:(q,c)∈actualOldNativeDetWindowPatch432 L r (e,d))
    (hclear:∀z:Seed,∀y∈sites z,11*r<dist (par e.1) y):
    actualFrozenLink sites L r tree q=false:=by
  classical
  have hn:¬(tree q=false ∧ ∃z:Seed,∃y∈sites z,
      dist (par q.1) y≤10*r∨dist (par (advance q.1 q.2)) y≤10*r):=by
    rintro ⟨_,z,y,hy,h⟩
    have hh:=actualOldNativeDetClearMidpointEndpoints432 L hL hNM r hr sites e q c d hq hclear z y hy
    rcases h with h|h <;> linarith [hh.1,hh.2]
  simp [actualFrozenLink,hn]

include hL hNM hr in
theorem actualOldNativeDetClearMidpointActive432(e q:Link N.val)(c d:Fin 3)
    (hq:(q,c)∈actualOldNativeDetWindowPatch432 L r (e,d))
    (hclear:∀z:Seed,∀y∈sites z,11*r<dist (par e.1) y):
    (q,c)∈actualOldOrdinaryActiveCols432 N M L sites r tree↔
      (q,c)∈actualOldOrdinaryActiveCols432 N M L (actualOldNativeEmptySeedSites432 (M:=M)) r tree:=by
  simp [actualOldOrdinaryActiveCols432,actualActiveLink,
    actualOldNativeDetClearMidpointFrozenFalse432 L hL hNM r hr sites tree e q c d hq hclear,
    actualOldNativeEmptyFrozenFalse432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetClearMidpointEndpoints432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetClearMidpointActive432
