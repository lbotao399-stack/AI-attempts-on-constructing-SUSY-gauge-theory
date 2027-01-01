import ActualOldNativeRawFallbackEligibleEdgeL1432
import ActualOldNativeRawUniformSelectedMaskGauge432
import ActualOldNativeRawReverseLikelihood432
/-! Exact gauge covariance of the original tagged-law weights, including
the failed-site eligibility and the full bond success predicate (not just
the joint intact endpoint mask). This is fixed-tag invariance; no
normalization after moving-field substitution is asserted. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
open XuGap.ActualPredictorTrueMean851
open scoped Matrix BigOperators Matrix.Norms.Operator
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

theorem actualOldNativeRawSiteEligibleGauge432(g:Site N.val→SU2)(U:Config N.val)(y:Site M.val)(a:TagA):
    rawSiteEligible432 G (actualOldLocalGaugeField432 g U) y a↔rawSiteEligible432 G U y a:=by
  have he(e:ActualOldRawPatchEdge432 T.lift):
    chord (rawAxial432 G (actualOldLocalGaugeField432 g U) y a ((G).edgeStart y e)*
      actualOldLocalGaugeField432 g U ((G).site y ((G).edgeStart y e),(G).edgeAxis y e)*
      (rawAxial432 G (actualOldLocalGaugeField432 g U) y a ((G).edgeEnd y e))⁻¹)=
    chord (rawAxial432 G U y a ((G).edgeStart y e)*
      U ((G).site y ((G).edgeStart y e),(G).edgeAxis y e)*
      (rawAxial432 G U y a ((G).edgeEnd y e))⁻¹):=by
      rw [actualOldNativeSharedRawAxialGauge432,actualOldNativeSharedRawAxialGauge432]
      unfold actualOldLocalGaugeField432
      rw [actualOldNativeRawSharedEdgeEndpoint432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y e]
      let z:=g ((G).site y ((G).root y))
      let l:=g ((G).site y ((G).edgeStart y e))
      let r:=g ((G).site y ((G).edgeEnd y e))
      let A:=rawAxial432 G U y a ((G).edgeStart y e)
      let B:=rawAxial432 G U y a ((G).edgeEnd y e)
      let v:=U ((G).site y ((G).edgeStart y e),(G).edgeAxis y e)
      change chord ((z*A*l⁻¹)*(l*v*r⁻¹)*(z*B*r⁻¹)⁻¹)=chord (A*v*B⁻¹)
      rw [show (z*A*l⁻¹)*(l*v*r⁻¹)*(z*B*r⁻¹)⁻¹=z*(A*v*B⁻¹)*z⁻¹ by group,chordConj]
  unfold rawSiteEligible432
  simp_rw [he,actualOldLocalGaugePlaquetteChord432]

theorem actualOldNativeRawSiteWeightGauge432(g:Site N.val→SU2)(U:Config N.val)(y:Site M.val)(a:TagA):
    actualOldNativeRawSiteBranchWeight432 G (actualOldLocalGaugeField432 g U) y a=
      actualOldNativeRawSiteBranchWeight432 G U y a:=by
  classical
  have hs:=actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U y
  have he:=actualOldNativeRawSiteEligibleGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U y
  have hF:(Finset.univ.filter (rawSiteEligible432 G (actualOldLocalGaugeField432 g U) y))=
      (Finset.univ.filter (rawSiteEligible432 G U y)):=by
    ext t
    simp [he t]
  simp [actualOldNativeRawSiteBranchWeight432,hs,he a,hF]

theorem actualOldNativeRawBondOKFullGauge432(g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)
    (hδQ:δQ≤1)(e:Link M.val)(hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432):
    rawBondOK432 G (actualOldLocalGaugeField432 g U) a e↔rawBondOK432 G U a e:=by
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

theorem actualOldNativeRawBondWeightGauge432(g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)
    (hδQ:δQ≤1)(e:Link M.val)(b:TagB)(hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432):
    actualOldNativeRawBondBranchWeight432 G (actualOldLocalGaugeField432 g U) a e b=
      actualOldNativeRawBondBranchWeight432 G U a e b:=by
  classical
  simp [actualOldNativeRawBondBranchWeight432,
    actualOldNativeRawBondOKFullGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U a hδQ e hδF hF]

theorem actualOldNativeRawReverseLikelihoodGauge432(g:Site N.val→SU2)(U:Config N.val)
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)(l:Site M.val×Option (Fin 4)):
    actualOldNativeRawReverseLikelihood432 G (actualOldLocalGaugeField432 g U) a b l=
      actualOldNativeRawReverseLikelihood432 G U a b l:=by
  rcases l with ⟨y,t⟩
  cases t with
  | none=>
    simp [actualOldNativeRawReverseLikelihood432,actualOldNativeRawSiteRelativeLikelihood432,
      actualOldNativeRawSiteWeightGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U]
  | some i=>
    simp [actualOldNativeRawReverseLikelihood432,actualOldNativeRawBondRelativeLikelihood432,
      actualOldNativeRawBondWeightGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U a hδQ (y,i) (b (y,i)) hδF hF]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSiteEligibleGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSiteWeightGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawBondOKFullGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawBondWeightGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawReverseLikelihoodGauge432
