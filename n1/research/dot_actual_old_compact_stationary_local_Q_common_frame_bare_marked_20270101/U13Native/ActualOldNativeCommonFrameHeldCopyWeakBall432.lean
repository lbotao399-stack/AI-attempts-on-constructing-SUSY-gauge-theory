import ActualOldNativeWeakCoarseBallFrame432
import ActualOldNativeCopyWeakFromCoarseBall432
import ActualOldNativeWeakCutSupport432
import ActualOldNativeRelativeCopyWeakBridge432

/-! The same actual local coarse axial gauge supplies BOTH literal
held W and copied centeredReplica(W) stored weak-ball predicates.
No inference of weak raw U. The gauge may depend on the physical
output anchor q, and is proof-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open Step17Source.Occupied.HardTwo
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldNativeCommonFrameHeldCopyWeakBall432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(q:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(D:ℕ)(hP:2*D+2<M.val)
    (W:Config M.val)(T:ℝ)(hT:0≤T)
    (hPlaquette:∀x:XuGap.ActualFiniteSU2OverlapU01.Site M.val,nativeSupDist (toNativeSite q) (toNativeSite x)≤D+2→
      ∀i j:Fin 4,chord (plaquetteGroup W x i j)≤T):
    let g:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 q D) W
    let gf:=fun x:XuGap.ActualFiniteSU2OverlapU01.Site N.val=>g (physicalParent (m:=M.val) step.L x)
    let δ:=6*T*(2*(D:ℝ)+2)
    (∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q) D,
      chord (actualOldLocalGaugeField432 gf (centeredReplica (n:=N.val) step.L W) e)≤δ) ∧
    (∀e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q) D,
      chord (actualOldLocalGaugeField432 g W e)≤δ):=by
  intro g gf δ
  have hδ:0≤δ:=by dsimp [δ];positivity
  have hC:=actualOldNativeWeakCoarseBallFrame432 q D hP W T hT hPlaquette
  have hC':∀e:Link M.val,nativeSupDist (toNativeSite q) (toNativeSite e.1)≤D→
      chord (actualOldLocalGaugeField432 g W e)≤δ:=by
    simpa [g,δ,Nat.cast_add,Nat.cast_mul] using hC
  constructor
  · intro e he
    have hRep:=actualOldNativeCopyCommonFrame432 (N:=N) (M:=M) step.L hNM W g e
    change chord (g (physicalParent step.L e.1)*centeredReplica (n:=N.val) step.L W e*
      (g (physicalParent step.L (advance e.1 e.2)))⁻¹)≤δ
    rw [hRep]
    exact actualOldNativeCopyWeakFromCoarseBall432 (N:=N) (M:=M) step.L
      (actualOldLocalGaugeField432 g W) (toNativeSite q) D δ hδ hC' e (Finset.mem_filter.mp he).2
  · intro e he
    exact hC' e (Finset.mem_filter.mp he).2

theorem actualOldNativeCommonFrameHeldCopyWeakBallWithReserve432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(q:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(D:ℕ)(hP:2*D+2<M.val)
    (W:Config M.val)(T:ℝ)(hT:0≤T)(δ:ℝ)(hδ:6*T*(2*(D:ℝ)+2)≤δ)
    (hPlaquette:∀x:XuGap.ActualFiniteSU2OverlapU01.Site M.val,nativeSupDist (toNativeSite q) (toNativeSite x)≤D+2→
      ∀i j:Fin 4,chord (plaquetteGroup W x i j)≤T):
    let g:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 q D) W
    let gf:=fun x:XuGap.ActualFiniteSU2OverlapU01.Site N.val=>g (physicalParent (m:=M.val) step.L x)
    (∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q) D,
      chord (actualOldLocalGaugeField432 gf (centeredReplica (n:=N.val) step.L W) e)≤δ) ∧
    (∀e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q) D,
      chord (actualOldLocalGaugeField432 g W e)≤δ):=by
  intro g gf
  have h:=actualOldNativeCommonFrameHeldCopyWeakBall432 (N:=N) (M:=M) step hNM q D hP W T hT hPlaquette
  exact ⟨fun e he=>(h.1 e he).trans hδ,fun e he=>(h.2 e he).trans hδ⟩

/-- All three actual stored weak balls in the SAME local common
frame from true coarse plaquette T and the original Eq(10.6)
relative-copy bound. No raw weak field assumption in this receiver. -/
theorem actualOldNativeCommonFrameThreeWeakBallsFromRelative432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(q:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(D:ℕ)(hP:2*D+2<M.val)
    (U:Config N.val)(W:Config M.val)(T:ℝ)(hT:0≤T)(Δ δ:ℝ)(hΔ:0≤Δ)
    (hδ:Δ+6*T*(2*(D:ℝ)+2)≤δ)
    (hPlaquette:∀x:XuGap.ActualFiniteSU2OverlapU01.Site M.val,nativeSupDist (toNativeSite q) (toNativeSite x)≤D+2→
      ∀i j:Fin 4,chord (plaquetteGroup W x i j)≤T)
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
  intro g gf
  let δcopy:=6*T*(2*(D:ℝ)+2)
  have hsmall:=actualOldNativeCommonFrameHeldCopyWeakBall432 (N:=N) (M:=M) step hNM q D hP W T hT hPlaquette
  have hreserve:δcopy≤δ:=by dsimp [δcopy]; linarith only [hδ,hΔ]
  have hraw:=actualOldNativeFineBallRawWeakFromRelativeCopy432 (N:=N) (M:=M)
    step gf U (centeredReplica (n:=N.val) step.L W) (toNativeSite q) D Δ δcopy δ hδ hRel hsmall.1
  exact ⟨hraw,fun e he=>(hsmall.1 e he).trans hreserve,fun e he=>(hsmall.2 e he).trans hreserve⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCommonFrameHeldCopyWeakBall432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCommonFrameHeldCopyWeakBallWithReserve432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCommonFrameThreeWeakBallsFromRelative432
