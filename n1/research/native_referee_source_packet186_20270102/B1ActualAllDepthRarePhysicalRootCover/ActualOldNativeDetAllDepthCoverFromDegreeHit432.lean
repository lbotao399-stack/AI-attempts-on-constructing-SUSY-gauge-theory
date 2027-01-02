import ActualOldNativeDetAllDepthCoverFromLabelReadHit432
import ActualOldNativeDetOriginalTailDegreeCover432
import ActualOldNativeDetPhysicalDegreeCoverPrice432
import ActualOldNativeDetCoverGeometric432
import ActualOldNativeDetActualDegreeReadHit432
/-! Exact original complete determinant physical site cover combination
from true per-degree read-hit prices, preserving original label types. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1DetAllDepthCoverN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetAllDepthCoverM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1DetAllDepthCoverMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "Label"=>ActualFirstPhysicalDeterminantLabel432 (Link N.val)
theorem actualOldNativeDetAllDepthCoverFromDegreeHit432(hLfit:0<L)(hNM:N.val=L*M.val)
    (G Gflat:Matrix Col Col ℝ)(O:NativeWindowRoster Col)
    (Sh W0 δW C0 δC α:ℝ)(hSh:0≤Sh)(hW0:0≤W0)(hδW:0≤δW)(hC0:0≤C0)(hδC:0≤δC)(hα:0≤α)
    (hWsmall:δW*Real.exp α≤1/2)(hCsmall:δC*Real.exp α≤1/2)
    (hWindowRead:∀ref:Bool,∀k:ℕ,∀p:Col,
      (∑i:Col,∑x:Col,∑w:Fin k→Col,if p∈actualFirstPhysicalDeterminantReads432 (.windowTail ref i x k w) then
        Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.windowTail ref i x k w)| else 0)≤Sh*(W0*δW^k))
    (hCovRead:∀k:ℕ,∀p:Col,
      (∑i:Col,∑w:Fin k→Col,if p∈actualFirstPhysicalDeterminantReads432 (.covarianceTail i k w) then
        Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O (.covarianceTail i k w)| else 0)≤Sh*(C0*δC^k))
    (b:ℕ)(root:NativeSite M.val):
    let J0:=(((2*b+1)^4*(12*L^4):ℕ):ℝ)*Sh
    let F:=fun l:Label=>if root∈actualOldNativeDetReadSiteSupport432 N M L b l then
        Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O l| *
        Real.exp (α*(actualOldNativeDetReadCenterSet432 N M L l).card) else 0
    Summable (fun l:ActualOldNativeDetOriginalTailLabel432 (Link N.val)=>F l.val)∧
    (∑'l:ActualOldNativeDetOriginalTailLabel432 (Link N.val),F l.val)≤
      4*J0*W0*Real.exp (3*α)+2*J0*C0*Real.exp (2*α):=by
  classical
  intro J0 F
  exact actualOldNativeDetAllDepthCoverFromLabelReadHit432 N M L hLfit hNM
    (fun l=>Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 G Gflat O O l|) (fun _=>Real.sqrt_nonneg _)
    Sh W0 δW C0 δC α hSh hW0 hδW hC0 hδC hα hWsmall hCsmall hWindowRead hCovRead b root
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetAllDepthCoverFromDegreeHit432
