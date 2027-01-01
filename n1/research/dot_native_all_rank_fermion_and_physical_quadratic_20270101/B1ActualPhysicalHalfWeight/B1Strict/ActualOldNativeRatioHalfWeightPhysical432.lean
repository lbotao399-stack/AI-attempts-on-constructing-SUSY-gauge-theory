import ActualOldNativeRatioHalfWeightChainRebound432
import ActualOldNativeRatioResidualWeightedCap432
import ActualOldNativePhysicalParentMetricUnified432
/-! Actual physical column shell supplies the square-root ratio
chain price from genuinely weighted E, not plain unweighted E.
For fixed stage parameters r large gives arbitrary half-weight
smallness by the original exponential window defect. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeInverseShell851
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualPrincipalPathPower851 XuGap.ActualRowColQuadratic851
 XuGap.ActualRatioHalfWeightChain851
open scoped Matrix BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1HalfN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1HalfM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1HalfMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>Link N.val×Fin 3
local notation "d"=>actualOldNativeColumnDist432 N M L
def actualOldNativeRatioHalfShell432(ρ:ℝ):ℝ:=
  Real.exp (ρ*(L:ℝ)/(L:ℝ))*nativeShellConstant (ρ/(L:ℝ))
theorem actualOldNativeRatioHalfRows432(hL:0<L)(hNM:N.val=L*M.val)
    (ρ B:ℝ)(hρ:0<ρ)(hB:0≤B)(E:Matrix Col Col ℝ)(hE:actualOldNativeWeightBoth432 d (4*ρ) E B):
    rowCap (halfWeight d ρ E) (Real.sqrt B*actualOldNativeRatioHalfShell432 L ρ)∧
      colCap (halfWeight d ρ E) (Real.sqrt B*actualOldNativeRatioHalfShell432 L ρ):=by
  have hs:∀i,∑j:Col,Real.exp (-ρ*d i j)≤actualOldNativeRatioHalfShell432 L ρ:=by
    intro i
    exact actualOldNativeColumnShell432 N M L hL hNM ρ hρ i
  have hrow:=actualHalfWeightRows d ρ B (actualOldNativeRatioHalfShell432 L ρ) E hB hE.1 hs
  have hsym(i j:Col):d i j=d j i:=dist_comm _ _
  have hET:∀i,∑j,weightAbs d (4*ρ) Eᵀ i j≤B:=by
    intro i
    have he(j:Col):weightAbs d (4*ρ) Eᵀ i j=weightAbs d (4*ρ) E j i:=by simp [weightAbs,hsym i j]
    simpa only [he] using hE.2 i
  have ht:=actualHalfWeightRows d ρ B (actualOldNativeRatioHalfShell432 L ρ) Eᵀ hB hET hs
  refine ⟨hrow,?_⟩
  intro j
  have he(i:Col):halfWeight d ρ Eᵀ j i=halfWeight d ρ E i j:=by simp [halfWeight,hsym i j]
  simpa only [he] using ht j
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioHalfRows432
