import ActualOldNativeScheduledRawSixCarryCanonicalUniformUsedHeld432
import ActualOldNativeCanonicalARegisteredSeedRosterEq432
import ActualOldNativeHeldTreeFromFixedGeometry432
import ActualOldNativeC3ScheduledRowChoice432
import ActualOldNativeSharedLiftWeakPathCap432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaPlaquette851 XuGap.ActualChosenSeedSector851
open scoped Matrix BigOperators
open MeasureTheory
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I) (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D:ℝ)
variable (v:ActualPhysicalRowScalars)(W:Config M.val)
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
variable (sites:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))(rHeld:ℝ)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (R r:ℕ)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Ubar"=>centeredReplica (n:=N.val) step.L W
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ
local notation "Arows"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T W axialDecode member decode
  δF δQ Cn a b hδQ steps row v R sites rHeld tag UF dchart cfrozen χfrozen
local notation "tree" => actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "IH" => ActualOldOrdinaryActiveCol432 N M step.L sites rHeld tree
local instance : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites rHeld
  (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)):=Classical.decEq _
variable (used:Finset (ActualOldOrdinaryActiveCol432 N M step.L sites rHeld
  (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)))
variable (zUsed:used→ℝ)
variable (unused:ActualOldOrdinaryActiveCol432 N M step.L sites rHeld
  (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
variable (y:ℝ)
local notation "gHeld" => (Real.sqrt y)⁻¹
local notation "z" => actualHeldCompletion used zUsed unused
local notation "U" => actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites rHeld Arows W UF gHeld z
variable (Dball K:ℕ)(ρ A:ℝ)
local notation "δ" => actualOldNativeOriginalWeakComparisonFinalCap432 step Dball K A
local notation "Q" => rawPredictor432 G U a b hδQ
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "η" => actualOldNativeScheduledFiveRate432 J step.J κmin D
local notation "Kf" => actualOldNativeScheduledMfCap432 J step.J κmin D
local notation "Kn" => actualOldNativeScheduledMnCap432 J step.J κmin D
local notation "Ke" => actualOldHistUniformEllCap432 J κmin row
local notation "Kc" => actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J step.J κmin D)
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
local notation "EF" => actualOldNativeE1FineLocalCap432 (ActualOrdinaryRowConstants.cdfine row) η Ke δ (step.L*r)
local notation "EN" => actualOldNativeE1NoiseLocalCap432 step.κ δ K
local notation "EC" => actualOldNativeE1FineLocalCap432 (ActualOrdinaryRowConstants.cdout row) η Kc δ r
local notation "E0" => actualOldNativeE1GlobalCap432 step row η Ke δ K
local notation "C0" => actualOldNativeMColCap432 step.L η Kf Kn
local notation "D0" => actualOldNativeMColDiffCap432 step.L (step.L*r) r η Kf Kn δ
local notation "Kcomp" => actualOldNativeScheduledNCap432 J step.J κmin D
local notation "Geom" => actualOldNativeLiftGeom432 η
local notation "HalfGeom" => actualOldNativeLiftGeom432 (η/2)
local notation "gWeak" => Geom*HalfGeom*(5184*Kf^2+1728*Kn^2+6912*Kcomp^2)*(2/η+2)*δ*step.L
  +Geom*HalfGeom*(5184*Real.exp η*Kf^2+1728*Kn^2+6912*Kcomp^2)*Real.exp (-(η/2)*(r:ℝ))
local notation "rWeak" => D0*E0+C0*(EF+EN)+EC

local notation "gRough" => 1+Geom^2*(1296*Kf^2+432*Kn^2+1728*Kcomp^2)
local notation "rRough" => actualOldNativeRegisteredRoughMismatchCap432 step row η Kf Kn Ke Kc
local notation "localGauge"=>fun q:C=>actualOldNativeWeakRectangleGauge432 (2*Dball+2) (actualOldNativeWeakBallRoot432 q.1 Dball) W
local notation "gf"=>fun (q:C) (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)=>localGauge q (physicalParent (m:=M.val) step.L x)
local notation "Ug"=>fun q:C=>actualOldLocalGaugeField432 (gf q) U
local notation "Ubg"=>fun q:C=>actualOldLocalGaugeField432 (gf q) Ubar
local notation "Wg"=>fun q:C=>actualOldLocalGaugeField432 (localGauge q) W
local notation "Qg"=>fun q:C=>actualOldLocalGaugeField432 (localGauge q) Q
local notation "Y"=>fun q:C=>registeredOrdinaryInput S step row v (Ug q) (Ubg q) (Wg q) (Qg q) R
local notation "weak" => actualOldNativeCanonicalWeakFaceRoster432 S step row v U Ubar W Q R ρ A
/-- Exact native source family specialized to actual same scheduled A0,
fixed original roster and genuine used/unused completion. The remaining
analytic/scheduling premises are unchanged from the original source;
fixed roster reentry is independent by the exact registry theorem. -/
def actualOldNativeScheduledSixCarryCanonicalAllChannelUsedHeldReceiver432 :=
  actualOldNativeScheduledRawSixCarryCanonicalUniformUsedHeld432 (hNM:=hNM)
      (T idH) axialDecode member decode δF δQ Cn J steps κmin D v W tag sites rHeld Arows UF used zUsed unused y
      a b hδQ R r Dball K ρ A
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledSixCarryCanonicalAllChannelUsedHeldReceiver432
