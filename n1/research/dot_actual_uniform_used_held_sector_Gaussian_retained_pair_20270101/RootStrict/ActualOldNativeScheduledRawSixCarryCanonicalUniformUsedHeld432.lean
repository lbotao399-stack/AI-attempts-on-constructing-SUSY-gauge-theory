import ActualOldNativeScheduledRawSixCarryCanonicalUniformHeld432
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
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators
open MeasureTheory
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I) (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D:ℝ)
variable (v:ActualPhysicalRowScalars)(W:Config M.val)
variable {Seed RowIndex:Type}[Fintype Seed][Fintype RowIndex]
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
variable (sites:Seed→Finset (NativeSite M.val))(rHeld:ℝ)
variable (Arows:XuGap.Sprint19.Rows (Link N.val×Fin 3) RowIndex)(UF:Config N.val)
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
local notation "Ubar"=>centeredReplica (n:=N.val) step.L W
variable (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (R r:ℕ)
variable (Dball K:ℕ)(ρ A:ℝ)
local notation "δ" => actualOldNativeOriginalWeakComparisonFinalCap432 step Dball K A
local notation "row" => actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
local notation "S" => actualOldDiagonalHistory432 steps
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
theorem actualOldNativeScheduledRawSixCarryCanonicalUniformUsedHeld432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀i:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2)
    (hrf:step.L*r≤R)(hrc:r≤R/step.L)
    (hLK:step.L≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hMember:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d)
    (hLift:∀i:I,(canonicalRoute (T.lift i)).length≤K)
    (hBall:3*(R/step.L)+4*(K/step.L)+10≤Dball)
    (hc:0≤(X).cdc)(ht:0≤(X).tc)(hcb:(X).cdc≤2*(X).bc)
    (ν:C→ℝ)(hν:∀q,0<ν q)
    (hF:0<δF)(hFuniform:δF≤actualOldNativeUniformDeltaF432)(hQ:0<δQ)(hA0:0≤A)
    (hMacro:((Dball:ℝ)+1)*A < Classical.choose (actualOldNativeFinalMacroThreshold432 step K δF δQ
      1 hF hQ (by norm_num)))
    (hK4:4*step.L≤K)
    (hPF:2*(2*step.L+2*K+2)+2<N.val)
    (hPC:2*Dball+2<M.val)
    (hf:((Dball+3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤ρ)
    (hn:((Dball+6:ℕ):ℝ)≤ρ):
    let g:C→ℝ:=fun q=>if q∈weak then 9*gWeak else gRough
    let e:CC C→ℝ:=fun q=>if q.1∈weak then 3*rWeak else rRough
    (|(∑q:C,mismatchEnergy (X).eval q)+(∑q:C,defectEnergy (X).eval q)|
      ≤ (∑q:C,(g q+ν q)*coarseBase (X).eval q)+(∑i:CC C,e i^2/ν i.1)/2) ∧
    (Finset.univ\weak).card≤
      24*(2*⌊ρ⌋₊+1)^4*(actualOldNativeVeryLargeFine432 S step row v U Ubar W Q R A).card+
      12*(2*⌊ρ⌋₊+1)^4*(actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q R A).card :=by
  exact actualOldNativeScheduledRawSixCarryCanonicalUniformHeld432 (hNM:=hNM)
      T axialDecode member decode δF δQ Cn J steps κmin D v W tag sites rHeld Arows UF gHeld z
      a b hδQ R r Dball K ρ A
      hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD hDen hBlock hrf hrc
      hLK hPLen hRLen hMember hLift hBall hc ht hcb ν hν hF hFuniform hQ hA0 hMacro
      hK4 hPF hPC hf hn

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledRawSixCarryCanonicalUniformUsedHeld432
