import ActualOldNativeHeldTreeOneUnified432
/-! Exact original possible-link selection, reusing the already installed
physical active mask in the canonical original one-grid Windows. -/
namespace XuGap.ActualGeneratedAffineMask851
open ActualGeneratedSeedGeometry851 ActualFiniteSU2OverlapU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed Row:Type}
def actualGeneratedSelectedRow (sites:Seed→Finset (NativeSite m))(L:ℕ)(r:ℝ)
    (tree:ActualFiniteSU2OverlapU01.Link n→Bool)(potential:Row→Finset (ActualFiniteSU2OverlapU01.Link n))
    (p:Row):Bool:=by
  classical exact decide (∃ e∈potential p,actualActiveLink sites L r tree e=true)
end
end XuGap.ActualGeneratedAffineMask851
#print axioms XuGap.ActualGeneratedAffineMask851.actualGeneratedSelectedRow
