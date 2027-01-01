import ActualOldNativeDetTailActualHalfCoefficient432
import ActualOldNativeRatioHalfWeightPhysical432
/-! Actual native physical shell contains the diagonal distance-zero
term. Thus half-weight reserve implies true norm smallness. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeInverseShell851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
theorem actualOldNativeDetPhysicalShellOne432(hL:0<L)(hNM:N.val=L*M.val)(η:ℝ)(hη:0<η):
    1≤actualOldNativeRatioHalfShell432 L η:=by
  let i:ActualOldOrdinaryNativeCol432 N:=Classical.choice inferInstance
  have h:=actualOldNativeColumnShell432 N M L hL hNM η hη i
  have h1:Real.exp (-η*actualOldNativeColumnDist432 N M L i i)≤
      ∑j:ActualOldOrdinaryNativeCol432 N,Real.exp (-η*actualOldNativeColumnDist432 N M L i j):=
    Finset.single_le_sum (f:=fun j=>Real.exp (-η*actualOldNativeColumnDist432 N M L i j))
      (fun j _=>Real.exp_nonneg _) (Finset.mem_univ i)
  simpa [actualOldNativeRatioHalfShell432,actualOldNativeColumnDist432] using h1.trans h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetPhysicalShellOne432
