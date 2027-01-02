import ActualOldNativeRawUniformGaugeSupport432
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


/-- Both endpoint and normalized bond success predicates are invariant under
the actual gauge (including fallback masks), once the uniform before-L
rooted uniqueness threshold is imposed. -/
theorem actualOldNativeRawUniformSelectedMaskGauge432
    (g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)(hδQ:δQ≤1)(e:Link M.val)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432):
    (rawSiteOK432 G (actualOldLocalGaugeField432 g U) e.1∧rawSiteOK432 G (actualOldLocalGaugeField432 g U) (advance e.1 e.2)∧
      rawBondOK432 G (actualOldLocalGaugeField432 g U) a e)↔
    (rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e):=by
  have hs:=actualOldNativeUniformThresholdSpec432
  obtain ⟨hsmall,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hδF hF
  have hFr:∀y:Site M.val,∀i:I,
      rawSelectedFrame432 G (actualOldLocalGaugeField432 g U) a y i=
      g ((G).site y ((G).root y))*rawSelectedFrame432 G U a y i*(g ((G).site y i))⁻¹:=
    fun y i=>actualOldNativeSharedRawUniformFrameGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      actualOldNativeUniformRho432 hδF hερ hsmall hBρ hBπ (hs.2.2.2 I) g U a y i
  have hc:=actualOldNativeSharedRawConnectorGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    g U a e (hFr e.1) (hFr (advance e.1 e.2))
  let l:=g ((G).site e.1 ((G).root e.1))
  let r:=g ((G).site (advance e.1 e.2) ((G).root (advance e.1 e.2)))
  let X:=rawConnector432 G U a e
  let X':=rawConnector432 G (actualOldLocalGaugeField432 g U) a e
  let w:=rawBondWeight432 G e
  have hconn:∀j,X' j=l*X j*r⁻¹:=hc
  have cost:∀q:SU2,actualObjective X' w (l*q*r⁻¹)=actualObjective X w q:=fun q=>
    actualOldNativeBondObjectiveGauge432 X X' w l r q hconn
  have pass:rawBondOK432 G (actualOldLocalGaugeField432 g U) a e↔rawBondOK432 G U a e:=by
    rw [rawBondOKActualCost432 G _ a e hδQ,rawBondOKActualCost432 G U a e hδQ]
    constructor
    · rintro ⟨q,hq⟩
      refine ⟨l⁻¹*q*r,?_⟩
      have he:=cost (l⁻¹*q*r)
      rw [show l*(l⁻¹*q*r)*r⁻¹=q by group] at he
      rw [←he]
      exact hq
    · rintro ⟨q,hq⟩
      exact ⟨l*q*r⁻¹,by rw [cost];exact hq⟩
  rw [actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U e.1,
    actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U (advance e.1 e.2),pass]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawUniformSelectedMaskGauge432
