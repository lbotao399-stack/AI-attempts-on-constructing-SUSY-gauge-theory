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
theorem actualOldNativeDetSumProd2_432{A B:Type}[Fintype A][Fintype B](g:A×B→ℝ):
    (∑z,g z)=∑i:A,∑j:B,g (i,j):=Fintype.sum_prod_type _
theorem actualOldNativeDetSumProd3_432{A B C:Type}[Fintype A][Fintype B][Fintype C](g:A×B×C→ℝ):
    (∑z,g z)=∑i:A,∑j:B,∑k:C,g (i,j,k):=by
  rw [actualOldNativeDetSumProd2_432]
  apply Finset.sum_congr rfl
  intro i _
  exact actualOldNativeDetSumProd2_432 _
variable (N M:ℕ+)(L:ℕ)
local instance b1DetDegreeLabelCoverN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetDegreeLabelCoverM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1DetDegreeLabelCoverMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "Label"=>ActualFirstPhysicalDeterminantLabel432 (Link N.val)
def actualOldNativeDetCoveredLabelWeight432(f0:Label→ℝ)(α:ℝ)(b:ℕ)(root:NativeSite M.val)(l:Label):ℝ:=
  if root∈actualOldNativeDetReadSiteSupport432 N M L b l then
      f0 l * Real.exp (α*(actualOldNativeDetReadCenterSet432 N M L l).card) else 0
theorem actualOldNativeDetWindowDegreeCoverFromHit432(hLfit:0<L)(hNM:N.val=L*M.val)
    (f0:Label→ℝ)(hf0:∀l,0≤f0 l)(α C:ℝ)(hα:0≤α)(hC:0≤C)
    (ref:Bool)(k b:ℕ)(root:NativeSite M.val)
    (hHit:∀p:Col,(∑i:Col,∑x:Col,∑w:Fin k→Col,if p∈actualFirstPhysicalDeterminantReads432 (.windowTail ref i x k w) then
      f0 (.windowTail ref i x k w) else 0)≤C):
    (∑i:Col,∑x:Col,∑w:Fin k→Col,actualOldNativeDetCoveredLabelWeight432 N M L f0 α b root (.windowTail ref i x k w))≤
      (((2*b+1)^4*(12*L^4):ℕ):ℝ)*C*Real.exp (α*((k+3:ℕ):ℝ)):=by
  classical
  let label:=fun z:Col×Col×(Fin k→Col)=>ActualFirstPhysicalDeterminantLabel432.windowTail ref z.1 z.2.1 k z.2.2
  let f:=fun z:Col×Col×(Fin k→Col)=>f0 (label z)
  have hh:=actualOldNativeDetDegreeSiteCoverPrice432 N M L hLfit hNM label f (fun z=>hf0 (label z)) α C hα hC (k+3) b
    (fun z=>actualOldNativeDetWindowReadCenterCard432 N M L ref z.1 z.2.1 k z.2.2)
    (fun p=>by rw [actualOldNativeDetSumProd3_432]; exact hHit p) root
  rw [actualOldNativeDetSumProd3_432] at hh
  exact hh
theorem actualOldNativeDetCovDegreeCoverFromHit432(hLfit:0<L)(hNM:N.val=L*M.val)
    (f0:Label→ℝ)(hf0:∀l,0≤f0 l)(α C:ℝ)(hα:0≤α)(hC:0≤C)
    (k b:ℕ)(root:NativeSite M.val)
    (hHit:∀p:Col,(∑i:Col,∑w:Fin k→Col,if p∈actualFirstPhysicalDeterminantReads432 (.covarianceTail i k w) then
      f0 (.covarianceTail i k w) else 0)≤C):
    (∑i:Col,∑w:Fin k→Col,actualOldNativeDetCoveredLabelWeight432 N M L f0 α b root (.covarianceTail i k w))≤
      (((2*b+1)^4*(12*L^4):ℕ):ℝ)*C*Real.exp (α*((k+2:ℕ):ℝ)):=by
  classical
  let label:=fun z:Col×(Fin k→Col)=>ActualFirstPhysicalDeterminantLabel432.covarianceTail z.1 k z.2
  let f:=fun z:Col×(Fin k→Col)=>f0 (label z)
  have hh:=actualOldNativeDetDegreeSiteCoverPrice432 N M L hLfit hNM label f (fun z=>hf0 (label z)) α C hα hC (k+2) b
    (fun z=>actualOldNativeDetCovReadCenterCard432 N M L z.1 k z.2)
    (fun p=>by rw [actualOldNativeDetSumProd2_432]; exact hHit p) root
  rw [actualOldNativeDetSumProd2_432] at hh
  exact hh
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowDegreeCoverFromHit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetCovDegreeCoverFromHit432
