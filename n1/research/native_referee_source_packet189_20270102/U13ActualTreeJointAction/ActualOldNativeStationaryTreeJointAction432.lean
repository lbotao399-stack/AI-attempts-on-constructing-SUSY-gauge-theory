import ActualOldNativeStationaryTreeLift432
import Step05ActualNativeJointGaugeOrbitAction432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance p531NZ : NeZero N.val:=⟨N.ne_zero⟩
local instance p531MZ : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance p531NE : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn

open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
def actualOldNativeStationaryRawAction432 (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)(a:Site M.val→TagA)(b:Link M.val→TagB)(hq:(G).δQ≤1)(U:Config N.val)(W:Config M.val):ℝ :=
  rawTopNativeSignedFineGroupScalar432 N steps row cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) U +
  (step.κ/2)*∑e:Link M.val,(2-traceReal (fundamental (W e*(rawPredictor432 G U a b hq e)⁻¹)))

theorem actualOldNativeStationaryGroupJointAction432 (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hq:(G).δQ≤1)(hd:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)(hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))(g:Site N.val→SU2)(U:Config N.val)(Φ:Site M.val→SU2)(W:Config M.val)(hRoot:∀y,g (fineCenter step.L step.hL hNM y)=Φ y*rawTopOriginalCenter432 G rad U y):
 actualOldNativeStationaryRawAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn steps row cut a b hq (actualOldLocalGaugeField432 g U) W =
 rawTopNativeSignedFineGroupScalar432 N steps row cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) U+
 (step.κ/2)*∑e:Link M.val,(2-traceReal (fundamental (W e*(rawTopOriginalJointBond432 G rad U a b hq Φ e)⁻¹))) :=by
  have hs:=actualOldNativeUniformThresholdSpec432
  obtain ⟨hsmall,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hd hF
  have hQ(e:Link M.val):rawPredictor432 G (actualOldLocalGaugeField432 g U) a b hq e=rawTopOriginalJointBond432 G rad U a b hq Φ e:=by
    have hh:=actualOldNativeSharedRawUniformBondGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn actualOldNativeUniformRho432 hd hερ hsmall hBρ hBπ (hs.2.2.2 I) g U a b hq e
    rw [hRoot,hRoot] at hh
    rw [hh]
    unfold rawTopOriginalJointBond432 rawTopOriginalCenteredBond432
    group
  unfold actualOldNativeStationaryRawAction432
  rw [rawTopNativeSignedFineGroupGauge432 N steps row hcap cut _ U g]
  simp_rw [hQ]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryGroupJointAction432
