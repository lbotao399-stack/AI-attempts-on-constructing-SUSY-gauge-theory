import ActualOldNativeRawPairReverse432
import ActualOldLocalGaugeStoredTransportCore432
import ActualOldNativeCenteredForestCoordinateCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaStraight851
open scoped BigOperators
theorem actualOldNativeSignedEndComm432{n:ℕ}[NeZero n](x:Site n)(p q:List Step):
    endSigned (endSigned x p) q=endSigned (endSigned x q) p:=by
  apply siteCoordInjective
  intro i
  change actualOldNativeCoord432 (endSigned (endSigned x p) q) i=
      actualOldNativeCoord432 (endSigned (endSigned x q) p) i
  simp only [actualOldNativeCoordEndSigned432]
  ring
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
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
theorem actualOldNativeSharedRawRootRead432(y:Site M.val):
    (G).site y ((G).root y)=fineCenter step.L step.hL hNM y:=by
  simp [actualOldNativeRawSharedSiteGeometry432,T.rootLift,canonicalRoute,axisRoute,endSigned]
theorem actualOldNativeSharedRawPairEndpoint432(y:Site M.val)(i j:I)(o:FrameOrder):
    endSigned ((G).site y i) ((G).pairPath y i j o)=(G).site y j:=
  actualOrderedRelativeEndpoint (fineCenter step.L step.hL hNM y) o (T.lift i) (T.lift j)
theorem actualOldNativeSharedRawRootEndpoint432(y:Site M.val)(i:I)(o:FrameOrder):
    endSigned ((G).site y ((G).root y)) ((G).rootPath y i o)=(G).site y i:=by
  rw [actualOldNativeSharedRawRootRead432]
  exact actualOrderedRouteEndpoint (fineCenter step.L step.hL hNM y) o (T.lift i)
theorem actualOldNativeSharedRawAxialEndpoint432(y:Site M.val)(a:TagA)(i:I):
    endSigned ((G).axialRoot y a) ((G).axialPath y a i)=(G).site y i:=
  actualOrderedRelativeEndpoint (fineCenter step.L step.hL hNM y) (axialDecode y a).2
    (T.lift (axialDecode y a).1) (T.lift i)
theorem actualOldNativeSharedRawLineEndpoint432(e:Link M.val)(b:TagB):
    endSigned ((G).site e.1 ((G).sampleLeft e b)) (List.replicate step.L (.inl e.2))=
      (G).site (advance e.1 e.2) ((G).sampleRight e b):=by
  change endSigned (endSigned (fineCenter step.L step.hL hNM e.1) (canonicalRoute (T.lift (member e b))))
    (List.replicate step.L (.inl e.2))=
      endSigned (fineCenter step.L step.hL hNM (advance e.1 e.2)) (canonicalRoute (T.lift (member e b)))
  rw [actualOldNativeSignedEndComm432]
  change endSigned (straightEnd (fineCenter step.L step.hL hNM e.1) e.2 step.L) _=_
  rw [fineCenterStraightEnd]
theorem actualOldNativeSharedRawPairGauge432(g:Site N.val→SU2)(U:Config N.val)(y:Site M.val)(i j:I)(o:FrameOrder):
    rawPair432 G (actualOldLocalGaugeField432 g U) y i j o=
      g ((G).site y i)*rawPair432 G U y i j o*(g ((G).site y j))⁻¹:=by
  unfold rawPair432
  rw [actualOldLocalGaugeTransport432,actualOldNativeSharedRawPairEndpoint432]
theorem actualOldNativeSharedRawRootGauge432(g:Site N.val→SU2)(U:Config N.val)(y:Site M.val)(i:I)(o:FrameOrder):
    rawRoot432 G (actualOldLocalGaugeField432 g U) y i o=
      g ((G).site y ((G).root y))*rawRoot432 G U y i o*(g ((G).site y i))⁻¹:=by
  unfold rawRoot432
  rw [actualOldLocalGaugeTransport432,actualOldNativeSharedRawRootEndpoint432]
theorem actualOldNativeSharedRawAxialGauge432(g:Site N.val→SU2)(U:Config N.val)(y:Site M.val)(a:TagA)(i:I):
    rawAxial432 G (actualOldLocalGaugeField432 g U) y a i=
      g ((G).site y ((G).root y))*rawAxial432 G U y a i*(g ((G).site y i))⁻¹:=by
  unfold rawAxial432
  rw [actualOldLocalGaugeTransport432,actualOldLocalGaugeTransport432,
    actualOldNativeSharedRawAxialEndpoint432,actualOldNativeSharedRawAxialEndpoint432]
  group
theorem actualOldNativeSharedRawSiteOKGauge432(g:Site N.val→SU2)(U:Config N.val)(y:Site M.val):
    rawSiteOK432 G (actualOldLocalGaugeField432 g U) y↔rawSiteOK432 G U y:=by
  have hEq:∀i j o σ,chord (rawRoot432 G (actualOldLocalGaugeField432 g U) y i σ*
      rawPair432 G (actualOldLocalGaugeField432 g U) y i j o*
      (rawRoot432 G (actualOldLocalGaugeField432 g U) y j σ)⁻¹)=
      chord (rawRoot432 G U y i σ*rawPair432 G U y i j o*(rawRoot432 G U y j σ)⁻¹):=by
    intro i j o σ
    rw [actualOldNativeSharedRawRootGauge432,actualOldNativeSharedRawPairGauge432,
      actualOldNativeSharedRawRootGauge432]
    have he:(g ((G).site y ((G).root y))*rawRoot432 G U y i σ*(g ((G).site y i))⁻¹)*
      (g ((G).site y i)*rawPair432 G U y i j o*(g ((G).site y j))⁻¹)*
      (g ((G).site y ((G).root y))*rawRoot432 G U y j σ*(g ((G).site y j))⁻¹)⁻¹=
      g ((G).site y ((G).root y))*
      (rawRoot432 G U y i σ*rawPair432 G U y i j o*(rawRoot432 G U y j σ)⁻¹)*
      (g ((G).site y ((G).root y)))⁻¹:=by group
    rw [he,chordConj]
  unfold rawSiteOK432
  simp_rw [hEq]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawSiteOKGauge432
