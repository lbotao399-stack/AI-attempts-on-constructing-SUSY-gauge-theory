import ActualOldNativeSelectedFineParentGauge432
import ActualOldNativeSelectedNoiseParentGauge432
import ActualOldNativeColorCompletedGramGauge432
import ActualOldNativeAllChannelPhysicalRowColorEquiv432
import ActualOldNativeSelectedGramBindingUnified432
/-! Actual generated canonical selected fine rows on same original
geometry/tree, true parent gauge covariance; frozen affine values
are not involved in L. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851 XuGap.ActualReplicaParent851
open XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualGeneratedAffineMask851
open scoped Matrix BigOperators
open Matrix
set_option maxHeartbeats 2500000
local notation "H" => ActualOldNativeAffineChannel432
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
variable (UF UF':Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A[" V "," F "]" => actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag F dchart cfrozen χfrozen
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "G[" h "]" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
local notation "Us[" V "," h "]" => actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h

local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "J"=>ActualOldNativeAllChannelColorlessRow432 N M
local notation "Q"=>ActualOldDirectCol432 N
local notation "ER"=>actualOldNativeAllChannelColorRowEquiv432 N M
local notation "act"=>actualActiveLink sites step.L r tree

theorem actualOldNativeCanonicalSelectedCoeffParentGauge432(g:Site M.val→SU2)(V:Config M.val)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hGood:∀h:H,∀e:Link M.val,actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree h e=true→
      rawSiteOK432 G[h] Us[V,h] e.1 ∧ rawSiteOK432 G[h] Us[V,h] (advance e.1 e.2)∧ rawBondOK432 G[h] Us[V,h] a e)
    (hmember:∀h:H,∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d):
    let V':=actualOldLocalGaugeField432 g V
    let gf:=fun e:Link N.val=>g (physicalParent (m:=M.val) step.L e.1)
    let gr:=fun p:J=>match p.2 with
      | .inl (f,i)=>g (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 p.1 f.1))
      | .inr e=>g (actualOldNativeAffineSignedSite432 p.1 e.1)
    ∀p:J,∀c:Fin 3,∀q:Q,
      (∑k:Fin 3,adjColor (gf q.1) k q.2*(Win).coeff (A[V',UF']) ((ER).symm (p,c)) (q.1,k))=
        ∑k:Fin 3,adjColor (gr p) c k*(Win).coeff (A[V,UF]) ((ER).symm (p,k)) q:=by
  intro V' gf gr
  have ha:∀e:Link N.val,∀c:Fin 3, (e,c)∈(Win).active↔act e=true:=by
    intro e c
    simp [actualOldOrdinaryNativeWindows432,actualOldOrdinaryActiveCols432]
  intro p c q
  by_cases he:act q.1=true
  · simp only [Windows.coeff,ha,he,if_true]
    rcases p with ⟨h,p⟩
    rcases p with ⟨f,i⟩|e
    · exact actualOldNativeSelectedFineParentGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut sites r tag UF UF' dchart cfrozen χfrozen g V h f i c q
    · exact actualOldNativeSelectedNoiseParentGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut sites r tag UF UF' dchart cfrozen χfrozen g V h e c q hδ hsmall (hGood h e) (hmember h e)
  · simp [Windows.coeff,ha,he]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalSelectedCoeffParentGauge432
