import ActualOldNativeCommonFrameHeldCopyWeakBall432
import ActualOldNativeHeldBallPlaquettesFromRawComparison432

/-! Direct actual three-ball receiver from true original raw-Q
comparison on each nearby coarse plaquette, actual local noise and
Eq(10.6) relative-copy. No separate held plaque callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeGroupedPathPrice851
open Step17Source.Occupied.HardTwo
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeCommonFrameThreeWeakBallsFromRawComparison432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(q:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(D:ℕ)(hP:2*D+2<M.val)
    (U:Config N.val)(W Q:Config M.val)(A T:ℝ)(hA:0≤A)(hT:0≤T)(Δ δ:ℝ)(hΔ:0≤Δ)
    (hδ:Δ+24*(A+T)*(2*(D:ℝ)+2)≤δ)
    (hNoise:∀e:Link M.val,nativeSupDist (toNativeSite q) (toNativeSite e.1)≤D+6→
      chord (W e*(Q e)⁻¹)≤T)
    (hCompare:∀x:XuGap.ActualFiniteSU2OverlapU01.Site M.val,nativeSupDist (toNativeSite q) (toNativeSite x)≤D+2→
      ∀i j:Fin 4,∃g:XuGap.ActualFiniteSU2OverlapU01.Site M.val→SU2,∃Qg:Config M.val,
      (∀e∈actualRouteReads x (physicalPlaquetteRoute i j),Qg e=actualOldLocalGaugeField432 g Q e)∧
      (∀e∈actualRouteReads x (physicalPlaquetteRoute i j),chord (Qg e)≤A))
    (hRel:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q) D,
      actualOldNativeRelativeChord432 (U e) (centeredReplica (n:=N.val) step.L W e)≤Δ):
    let g:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 q D) W
    let gf:=fun x:XuGap.ActualFiniteSU2OverlapU01.Site N.val=>g (physicalParent (m:=M.val) step.L x)
    (∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q) D,
      chord (actualOldLocalGaugeField432 gf U e)≤δ) ∧
    (∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q) D,
      chord (actualOldLocalGaugeField432 gf (centeredReplica (n:=N.val) step.L W) e)≤δ) ∧
    (∀e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q) D,
      chord (actualOldLocalGaugeField432 g W e)≤δ):=by
  have hPlaq:=actualOldNativeHeldBallPlaquettesFromRawComparison432 W Q q D A T hA hT hNoise hCompare
  have hθ:0≤4*(A+T):=by positivity
  have hreserve:Δ+6*(4*(A+T))*(2*(D:ℝ)+2)≤δ:=by convert hδ using 1 <;> ring
  exact actualOldNativeCommonFrameThreeWeakBallsFromRelative432 (N:=N) (M:=M)
    step hNM q D hP U W (4*(A+T)) hθ Δ δ hΔ hreserve hPlaq hRel

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCommonFrameThreeWeakBallsFromRawComparison432
