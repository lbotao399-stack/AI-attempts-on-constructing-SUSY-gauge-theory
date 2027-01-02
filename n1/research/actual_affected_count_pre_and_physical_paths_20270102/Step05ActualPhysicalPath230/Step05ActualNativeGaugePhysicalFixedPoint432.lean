import Step05ActualNativeJointPhysicalFixedPoint432
import Step05ActualNativeGaugePhysicalWindow432

/-! Fixed actual lifted joint cell label embeds in every sufficiently
large physical window, with anchor radius fixed before window size
and period. This removes arbitrary interior distance callbacks for
literal original Q0 entry convergence clients. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators

variable {N M:ℕ+}
local instance gFixN:NeZero N.val:=⟨N.ne_zero⟩
local instance gFixM:NeZero M.val:=⟨M.ne_zero⟩
local instance gFixMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}

theorem rawTopNativeGaugePhysicalFixedPoint432(P R:ℕ)(hP:2*P<M.val)(hRP:R≤P)
    (z:LiftVector)(hz:∀i,|z i|≤(R:ℤ))(i:MidResidue step.L)(c:Fin 3):
    let point:RawTopNativeGaugePhysicalWindow432 step.L P:=
      (rawTopNativeLiftWindowPoint432 P z (fun j=>(hz j).trans (by exact_mod_cast hRP)),i,c)
    rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hP point=
        (rawTopNativeGaugeCellEquiv432 (hNM:=hNM)).symm ((fun j=>(z j:ZMod M.val)),i,c)∧
    dist (0:NativeSite M.val)
      (rawTopNativeFineGaugeAnchor432 N M step.L (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hP point))≤R:=by
  classical
  intro point
  have he:rawTopNativeLiftWindowEmbed432 P hP point.1=(fun j=>(z j:ZMod M.val)):=by
    change toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) (rawTopNativeLiftWindowCoord432 P point.1))=_
    rw [rawTopNativeLiftedNativeCoord432]
    dsimp [point]
    rw [rawTopNativeLiftWindowPointCoord432]
  refine ⟨?_,?_⟩
  · change (rawTopNativeGaugeCellEquiv432 (hNM:=hNM)).symm (rawTopNativeLiftWindowEmbed432 P hP point.1,point.2)=_
    rw [he]
  · rw [rawTopNativeGaugePhysicalWindowAnchor432 (hNM:=hNM),he]
    let d:=XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (0:NativeSite M.val) (fun j=>(z j:ZMod M.val))
    change (d:ℝ)≤(R:ℝ)
    have hd:d≤R:=by
      exact Nat.find_min' (XuGap.ActualNativeFaceSelectorBall851.existsRadius (0:NativeSite M.val) (fun j=>(z j:ZMod M.val)))
        ⟨z,by funext j;change (0:ZMod M.val)+(z j:ZMod M.val)=_;exact zero_add _,hz⟩
    exact_mod_cast hd

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugePhysicalFixedPoint432
