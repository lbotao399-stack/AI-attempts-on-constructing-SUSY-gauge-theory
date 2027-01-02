import ActualOldNativeSignedMismatchNoisePhysicalCenter432
import ActualOldNativeRawBondReadsFromPhysicalCenter432
import ActualOldNativeSignedT0LocalQFromWeakReads432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851
noncomputable section
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
set_option maxHeartbeats 1800000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "AA" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "BB" => ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty BB:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:PS M.val→FrameOrder)(δF δQ Cn:ℝ)
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order 0 δF δQ Cn
local notation "T" => actualOldNativeLiteralT0432 step.L step.J hNM order 0
variable (h:ActualOldNativeAffineChannel432)
/- Same actual old signed source; let-bound original gauged fields
are literal actual physical values, not callbacks. -/
theorem actualOldNativeSignedMismatchSupportQLocal432
    (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U:Config N.val)(W:Config M.val)(R:ℕ)
    (a a':PS M.val→AA)(b b':Link M.val→BB)(hδQ:δQ≤1)(g:PS M.val→SU2)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)(hOdd:step.L%2=1)
    (q:CC (RegisteredFace M.val))(Dball K:ℕ)(δ:ℝ)(hδ:0≤δ)
    (hsmall:25*(K:ℝ)*δ<1)(hpassF:3*(K:ℝ)*δ<δF)(hpassQ:(25*(K:ℝ)*δ)^2/2<δQ)
    (hLK:step.L≤K)(hD:R/step.L+1+2*(K/step.L)+3≤Dball)
    (hLift:∀i:I,(canonicalRoute ((T).lift i)).length≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o ((T).lift j-(T).lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o ((T).lift i)).length≤K)
    (g0:PS N.val→SU2)
    (hFine:∀f∈actualOldFineParentWeakSet432 (N:=N) step.L
      (toNativeSite (actualOldNativeAffineSignedSite432 h q.1.1)) Dball,
        chord (actualOldLocalGaugeField432 g0 U f)≤δ)
    (p:BC (RegisteredBond M.val)):
    let gf:=fun x:PS N.val=>g (physicalParent (m:=M.val) step.L x)
    let Ug:=actualOldLocalGaugeField432 gf (actualOldNativeAffineSignedField432 U h)
    let Ubg:=actualOldLocalGaugeField432 gf (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L W) h)
    let Wg:=actualOldLocalGaugeField432 g (actualOldNativeAffineSignedField432 W h)
    let Qg:=actualOldLocalGaugeField432 g (actualOldNativeAffineSignedField432 (rawPredictor432 G U a b hδQ) h)
    let Y:=registeredOrdinaryInput S step row v Ug Ubg Wg Qg R
    Y.M (.inr p) q≠0→Qg p.1=rawPredictor432 G Ug a' b' hδQ p.1:=by
  intro gf Ug Ubg Wg Qg Y hp
  have hn:=actualOldNativeSignedMismatchNoisePhysicalCenter432 S step row v Ug Ubg Wg Qg R h q p hp
  refine actualOldNativeSignedT0LocalQFromWeakReads432 (hNM:=hNM) order δF δQ Cn h
    U a a' b b' hδQ hδF hF p.1.1 p.1.2 hOdd g0 g K δ hδ hsmall hpassF hpassQ hLK
    hPLen hRLen ?_
  intro f hf
  apply hFine f
  exact actualOldNativeRawBondReadsFromPhysicalCenter432 (hNM:=hNM) T
    (fun (_:PS M.val) (x:AA)=>x) (fun (_:Link M.val) (x:BB)=>x.val)
    (fun _=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn
    (actualOldNativeAffineSignedSite432 h q.1.1) (actualOldNativeAffineSignedStored432 h p.1)
    (R/step.L+1) Dball K hn hD hLK hLift hPLen hRLen f hf
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedMismatchSupportQLocal432
