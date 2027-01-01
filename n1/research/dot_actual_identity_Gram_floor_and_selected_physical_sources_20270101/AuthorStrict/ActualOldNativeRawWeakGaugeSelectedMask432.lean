import ActualOldNativeRawUniformSelectedMaskGauge432
import ActualOldRawBondPhysicalWeakSuccess432
import ActualOldNativeRawUniformThresholdSpec432
import ActualOldNativeRawFrameBondGauge432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open XuGap.ActualPredictorTrueMean851
open XuGap.ActualNativeGroupedPathPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn



/-- Original selected success mask discharged on a true local weak path
bank in any actual gauge and transported back to the same physical U.
No derivative or Borel condition is assumed here. -/
theorem actualOldNativeRawWeakGaugeSelectedMask432
    (g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)(hδQ:δQ≤1)(e:Link M.val)
    (K:ℕ)(δ:ℝ)(hδ:0≤δ)(hsmall:25*(K:ℝ)*δ<1)
    (hpassF:3*(K:ℝ)*δ<δF)(hpassQ:(25*(K:ℝ)*δ)^2/2<δQ)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)(hL:step.L≤K)
    (hPLen:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,((G).pairPath y i j o).length≤K)
    (hRLen:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,((G).rootPath y i o).length≤K)
    (hPRead:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,∀f∈actualRouteReads
      ((G).site y i) ((G).pairPath y i j o),chord ((actualOldLocalGaugeField432 g U) f)≤δ)
    (hRRead:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,∀f∈actualRouteReads
      ((G).site y ((G).root y)) ((G).rootPath y i o),chord ((actualOldLocalGaugeField432 g U) f)≤δ)
    (hSRead:∀j:TagB,∀f∈actualRouteReads ((G).site e.1 ((G).sampleLeft e j))
      (List.replicate step.L (.inl e.2)),chord ((actualOldLocalGaugeField432 g U) f)≤δ):
    rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e:=by
  let rev:=actualOldNativeRawReverseOrderEquiv432
  have hrev:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,
      rawPair432 G (actualOldLocalGaugeField432 g U) y j i (rev o)=
      (rawPair432 G (actualOldLocalGaugeField432 g U) y i j o)⁻¹:=by
    intro y _ i j o
    exact actualOldNativeSharedRawPairReverse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      (actualOldLocalGaugeField432 g U) y i j o
  have hself:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i o,
      rawPair432 G (actualOldLocalGaugeField432 g U) y i i o=1:=by
    intro y _ i o
    exact actualOldNativeSharedRawPairSelf432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      (actualOldLocalGaugeField432 g U) y i o
  have hPass:=actualOldRawBondPhysicalWeakSuccess432 G (actualOldLocalGaugeField432 g U) a hδQ e rev K δ hδ
    hsmall hpassF hpassQ hL hrev hself hPLen hRLen hPRead hRRead hSRead
  exact (actualOldNativeRawUniformSelectedMaskGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    g U a hδQ e hδF hF).mp hPass
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawWeakGaugeSelectedMask432
