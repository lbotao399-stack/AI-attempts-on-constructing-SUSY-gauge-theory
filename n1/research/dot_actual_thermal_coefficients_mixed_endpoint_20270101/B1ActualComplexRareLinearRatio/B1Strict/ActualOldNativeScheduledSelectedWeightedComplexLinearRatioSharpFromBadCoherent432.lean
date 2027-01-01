import ActualOldNativeRatioComplexCouplingPrice432
import ActualOldNativeScheduledSelectedWeightedAffineSourceSharpFromBadCoherent432
import ActualOldNativeCanonicalRatioLinearFromWeightedFloor432
import ActualOldNativeRatioLinearPrice432
import ActualOldNativeScheduledSelectedAffineSourceSharpFromBadCoherent432
import ActualOldNativeAllChannelAnchorShell432
import ActualOldNativeAffineWeightDischarge432
import ActualOldNativeScheduledSelectedRawOffsetSharpFromBadCoherent432
import ActualOldNativeCanonicalSelectedAffineOffsetBound432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualResolventExponential851
  XuGap.ActualNativeInverseShell851 XuGap.ActualPrincipalPathPower851
open MeasureTheory
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualRepairCompatiblePair851 XuGap.ActualSelectedWindowMean851 XuGap.ActualSelectedCovarianceDerived851
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option quotPrecheck false
variable {N M:ℕ+}
local instance b1SelectedAffineSharpTCNWeightedLinearComplex : NeZero N.val:=⟨N.ne_zero⟩
local instance b1SelectedAffineSharpTCMWeightedLinearComplex : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1SelectedAffineSharpTCNonemptyWeightedLinearComplex : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(κmin D0:ℝ)
variable (v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J step.J κmin D0
local notation "η"=>actualOldNativeScheduledFiveRate432 J step.J κmin D0
local notation "Kf"=>actualOldNativeScheduledMfCap432 J step.J κmin D0
local notation "Kn"=>actualOldNativeScheduledMnCap432 J step.J κmin D0
local notation "Ke"=>actualOldHistUniformEllCap432 J κmin row
local notation "Kec"=>actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J step.J κmin D0)
local notation "Ggeom"=>actualOldNativeLiftGeom432 η
local notation "Hgeom"=>actualOldNativeLiftGeom432 (η/2)
local notation "WCap"=> (3*(Fintype.card HistTwo:ℝ)*Kec)*Hgeom
local notation "BCap"=>Real.sqrt (row).cdout+WCap
local notation "EF"=>actualOldNativeFineEllCap432 η Ke
variable (U:Config N.val)(Q:Config M.val)
local notation "Xraw"=>registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v U Ubar V Q cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset (NativeSite M.val))
local notation "sites"=>generatedSeedSites Xraw step.L id Sf Sn Bad
local instance b1SelectedAffineSharpTCMetricWeightedLinearComplex : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (r:ℝ)(tag:Site M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "X" h:arg =>actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  a b hδQ steps row v V cut h
variable (P:ℕ)
local notation "Knoise"=>(1+50*(((step.L+8*P)/step.L+4:ℕ):ℝ))*(6*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2))
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "Row"=>ActualOldNativeAllChannelInputRow432 N M
local notation "AA"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "F0" A:arg =>actualOldNativeScheduledSelectedRawOffsetPrice432 (step:=step) J κmin D0 1 A A (Knoise*A)
local instance b1SelLinActiveSharpComplex : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _
theorem actualOldNativeScheduledSelectedWeightedComplexLinearRatioSharpFromBad432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (ht:0≤v.tc)(hr:0<v.rsel)(hσ:v.rsel⁻¹≤η/2)
    (A:ℝ)(ht0:0≤v.t)(hA0:0≤A)(htc:v.tc≤A*v.t)
    (hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (hBad:Bad=actualOldNativeOutputBadSites432 (actualOldDiagonalHistory432 steps) step row v U Ubar V Q cut)
    (hPeriod:2*(2*((step.L+8*P)/step.L)+3)+2<M.val)
    (hFineRadius:(cut:ℝ)/(step.L:ℝ)+3≤10*r-((cut+4:ℕ):ℝ)/(step.L:ℝ)-2)
    (hNoiseRadius:((2*((step.L+8*P)/step.L)+5:ℕ):ℝ)+1≤10*r-((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)-2)
    (hSmall:3*(((step.L+8*P)/step.L+4:ℕ):ℝ)*(6*v.tc*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2))<1)
    (hPass:3*(((step.L+8*P)/step.L+4:ℕ):ℝ)*(6*v.tc*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2))<δF)
    (B:ℝ)(hB:0≤B)
    (hs:0<cfrozen*v.t)(hχ:∀x,0≤χfrozen x∧χfrozen x≤1)
    (hSupport:∀x,χfrozen x≠0→x≤2)
    (ρ:ℝ)(hρ:0≤ρ)
    (hRow:∀i:Row,∑q:Col,|(AA).L i q| * Real.exp (ρ*dist
      (actualOldNativeAllChannelRowAnchor432 N M step.L i) (actualOldNativePhysicalColumnAnchor432 N M step.L q))≤B)
    (hCol:∀q:Col,∑i:Row,|(AA).L i q| * Real.exp (ρ*dist
      (actualOldNativeAllChannelRowAnchor432 N M step.L i) (actualOldNativePhysicalColumnAnchor432 N M step.L q))≤B)
    (m BW y C:ℝ)(βc:ℂ)(hC:0≤C)(hβ:‖βc‖≤C*y)(hm:0<m)(hm1:m≤1)(hBW:0≤BW)(hρpos:0<ρ)(hy:0<y)(hrLarge:200≤r)
    (hG:(fullSelectedGram Win AA-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hGR:∀i,∑j,weightAbs (actualOldNativeColumnDist432 N M step.L) ρ (fullSelectedGram Win AA) i j≤BW)
    (hGC:∀j,∑i,weightAbs (actualOldNativeColumnDist432 N M step.L) ρ (fullSelectedGram Win AA) i j≤BW)
    (i:ActualOldOrdinaryActiveCol432 N M step.L sites r tree):
    let Jcap:=(B*(F0 A+2*B*cfrozen))*v.t
    let GG:=fullSelectedGram Win AA
    let j:=fullSelectedSource Win AA
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) step.L r
    let M0:=BW+2
    let γ:=splitRate ρ (1+BW/M0) ((M0-m)/M0)
    let K:=M0⁻¹*splitConstant ρ (1+BW/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 step.L γ
    let σ:=min (ρ/2) (γ/4)
    let ε:=Real.exp (-σ*(r/25))*(BW*K)
    ratioPrice GG O j βc (Real.sqrt y)⁻¹ (Win).loc (.linear i)≤
      Real.sqrt (C*Real.sqrt y*(BW*(ε*K)*Jcap)):=by
  classical
  let Jcap:=(B*(F0 A+2*B*cfrozen))*v.t
  let GG:=fullSelectedGram Win AA
  let j:=fullSelectedSource Win AA
  let O:=actualOldReversePhysicalAllWindows432 (N:=N) step.L r
  have hF:0≤F0 A:=by unfold actualOldNativeScheduledSelectedRawOffsetPrice432;positivity
  have hJcap:0≤Jcap:=by
    dsimp [Jcap]
    rw [show B*(F0 A+2*B*cfrozen)*v.t=B*(F0 A*v.t+2*B*(cfrozen*v.t)) by ring]
    positivity
  have hJ:=(actualOldNativeScheduledSelectedWeightedAffineSourceSharpFromBad432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a b hδQ J steps κmin D0 v cut U Q Sf Sn Bad r tag P UF dchart cfrozen χfrozen
    hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock ht hr hσ A ht0 hA0 htc
    hLift hBad hPeriod hFineRadius hNoiseRadius hSmall hPass B hB hs hχ hSupport ρ hρ hRow hCol).2
  have hPrice:=actualOldNativeCanonicalRatioLinearFromWeightedFloor432 N M step.L step.hL hNM sites r hrLarge tree AA m ρ BW
    hm hm1 hρpos hBW hG hGR hGC j Jcap hJcap hJ ((Win).loc i)
  exact (actualOldNativeRatioComplexLinearPrice432 GG O j βc y C hy hC hβ (Win).loc i).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hPrice (mul_nonneg hC (Real.sqrt_nonneg _))))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledSelectedWeightedComplexLinearRatioSharpFromBad432
