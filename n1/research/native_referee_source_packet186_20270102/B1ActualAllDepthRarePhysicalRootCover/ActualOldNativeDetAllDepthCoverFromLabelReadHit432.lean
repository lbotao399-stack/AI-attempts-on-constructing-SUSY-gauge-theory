import ActualOldNativeDetDegreeCoverFromLabelHit432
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
local instance b1DetAllDepthLabelCoverN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetAllDepthLabelCoverM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1DetAllDepthLabelCoverMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "Label"=>ActualFirstPhysicalDeterminantLabel432 (Link N.val)
theorem actualOldNativeDetAllDepthCoverFromLabelReadHit432(hLfit:0<L)(hNM:N.val=L*M.val)
    (f0:Label→ℝ)(hf0:∀l,0≤f0 l)
    (Sh W0 δW C0 δC α:ℝ)(hSh:0≤Sh)(hW0:0≤W0)(hδW:0≤δW)(hC0:0≤C0)(hδC:0≤δC)(hα:0≤α)
    (hWsmall:δW*Real.exp α≤1/2)(hCsmall:δC*Real.exp α≤1/2)
    (hWindowRead:∀ref:Bool,∀k:ℕ,∀p:Col,
      (∑i:Col,∑x:Col,∑w:Fin k→Col,if p∈actualFirstPhysicalDeterminantReads432 (.windowTail ref i x k w) then
        f0 (.windowTail ref i x k w) else 0)≤Sh*(W0*δW^k))
    (hCovRead:∀k:ℕ,∀p:Col,
      (∑i:Col,∑w:Fin k→Col,if p∈actualFirstPhysicalDeterminantReads432 (.covarianceTail i k w) then
        f0 (.covarianceTail i k w) else 0)≤Sh*(C0*δC^k))
    (b:ℕ)(root:NativeSite M.val):
    let J0:=(((2*b+1)^4*(12*L^4):ℕ):ℝ)*Sh
    let F:=fun l:Label=>if root∈actualOldNativeDetReadSiteSupport432 N M L b l then
        f0 l *
        Real.exp (α*(actualOldNativeDetReadCenterSet432 N M L l).card) else 0
    Summable (fun l:ActualOldNativeDetOriginalTailLabel432 (Link N.val)=>F l.val)∧
    (∑'l:ActualOldNativeDetOriginalTailLabel432 (Link N.val),F l.val)≤
      4*J0*W0*Real.exp (3*α)+2*J0*C0*Real.exp (2*α):=by
  classical
  intro J0 F
  have hJ0:0≤J0:=mul_nonneg (Nat.cast_nonneg _) hSh
  have hf(l:Label):0≤F l:=by
    unfold F
    split
    · exact mul_nonneg (hf0 l) (Real.exp_nonneg _)
    · exact le_rfl
  have hWindow(ref:Bool)(k:ℕ):(∑i:Col,∑x:Col,∑w:Fin k→Col,F (.windowTail ref i x k w))≤
      (J0*W0)*δW^k*Real.exp (α*((k:ℝ)+3)):=by
    have hh:=actualOldNativeDetWindowDegreeCoverFromHit432 N M L hLfit hNM f0 hf0 α (Sh*(W0*δW^k)) hα (by positivity)
      ref k b root (hWindowRead ref k)
    refine hh.trans_eq ?_
    unfold J0
    push_cast
    ring
  have hCov(k:ℕ):(∑i:Col,∑w:Fin k→Col,F (.covarianceTail i k w))≤
      (J0*C0)*δC^k*Real.exp (α*((k:ℝ)+2)):=by
    have hh:=actualOldNativeDetCovDegreeCoverFromHit432 N M L hLfit hNM f0 hf0 α (Sh*(C0*δC^k)) hα (by positivity)
      k b root (hCovRead k)
    refine hh.trans_eq ?_
    unfold J0
    push_cast
    ring
  have hw(ref:Bool):=actualOldNativeDetCoverGeometric432 (fun k:ℕ=>∑i:Col,∑x:Col,∑w:Fin k→Col,F (.windowTail ref i x k w))
    (J0*W0) δW α 3 (by positivity) hδW hα hWsmall
    (fun _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>hf _) (hWindow ref)
  have hc:=actualOldNativeDetCoverGeometric432 (fun k:ℕ=>∑i:Col,∑w:Fin k→Col,F (.covarianceTail i k w))
    (J0*C0) δC α 2 (by positivity) hδC hα hCsmall
    (fun _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>hf _) hCov
  have hh:=actualOldNativeDetOriginalTailDegreeCover432 F hf
    (2*(J0*W0)*Real.exp (α*(3:ℕ))) (2*(J0*C0)*Real.exp (α*(2:ℕ))) hw hc
  exact ⟨hh.1,hh.2.trans_eq (by push_cast;ring)⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetAllDepthCoverFromLabelReadHit432
