import ActualOldNativeScheduledAllChannelWeightedFullSourceBound432
import ActualOldNativeCanonicalRatioLinearFromWeightedFloor432
import ActualOldNativeRatioLinearPrice432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open MeasureTheory
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualRepairCompatiblePair851 XuGap.ActualPrincipalPathPower851 XuGap.ActualSelectedWindowMean851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedCovarianceDerived851 XuGap.ActualResolventExponential851 XuGap.ActualNativeInverseShell851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {N M:ℕ+}
local instance b1ScheduledAllChannelWeightedLinearRatioPriceN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1ScheduledAllChannelWeightedLinearRatioPriceM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1ScheduledAllChannelWeightedLinearRatioPriceNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
variable {Seed:Type}[Fintype Seed]
local instance b1ScheduledAllChannelWeightedLinearRatioPriceMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local instance b1SchedLinearActive : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "AA"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen

theorem actualOldNativeScheduledAllChannelWeightedLinearRatioPrice432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (ht:0≤v.tc)(hr:0<v.rsel)(hσ:v.rsel⁻¹≤η/2)
    (t A:ℝ)(ht0:0≤t)(hA0:0≤A)(htc:v.tc≤A*t)
    (B:ℝ)(hB:0≤B)
    (hs:0<cfrozen*v.t)(hχ:∀x,0≤χfrozen x∧χfrozen x≤1)
    (hSupport:∀x,χfrozen x≠0→x≤2)
    (ρ:ℝ)(hρ:0≤ρ)
    (hRow:∀i:ActualOldNativeAllChannelInputRow432 N M,∑q:Col,|(AA).L i q| * Real.exp (ρ*dist
      (actualOldNativeAllChannelRowAnchor432 N M step.L i) (actualOldNativePhysicalColumnAnchor432 N M step.L q))≤B)
    (hCol:∀q:Col,∑i:ActualOldNativeAllChannelInputRow432 N M,|(AA).L i q| * Real.exp (ρ*dist
      (actualOldNativeAllChannelRowAnchor432 N M step.L i) (actualOldNativePhysicalColumnAnchor432 N M step.L q))≤B)
    (m BW y:ℝ)(hm:0<m)(hm1:m≤1)(hBW:0≤BW)(hρpos:0<ρ)(hy:0<y)(hrLarge:200≤r)
    (hG:(fullSelectedGram Win AA-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hGR:∀i,∑j,weightAbs (actualOldNativeColumnDist432 N M step.L) ρ (fullSelectedGram Win AA) i j≤BW)
    (hGC:∀j,∑i,weightAbs (actualOldNativeColumnDist432 N M step.L) ρ (fullSelectedGram Win AA) i j≤BW)
    (i:ActualOldOrdinaryActiveCol432 N M step.L sites r tree):
    let F:=actualOldNativeScheduledAllChannelRawOffsetPrice432 (step:=step) J κmin D0 t A
    let Jcap:=B*(F+B*(2*(cfrozen*v.t)))
    let GG:=fullSelectedGram Win AA
    let j:=fullSelectedSource Win AA
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) step.L r
    let M0:=BW+2
    let γ:=splitRate ρ (1+BW/M0) ((M0-m)/M0)
    let K:=M0⁻¹*splitConstant ρ (1+BW/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 step.L γ
    let σ:=min (ρ/2) (γ/4)
    let ε:=Real.exp (-σ*(r/25))*(BW*K)
    ratioPrice GG O j (y:ℂ) (Real.sqrt y)⁻¹ (Win).loc (.linear i)≤
      Real.sqrt (Real.sqrt y*(BW*(ε*K)*Jcap)):=by
  classical
  let F:=actualOldNativeScheduledAllChannelRawOffsetPrice432 (step:=step) J κmin D0 t A
  let Jcap:=B*(F+B*(2*(cfrozen*v.t)))
  let GG:=fullSelectedGram Win AA
  let j:=fullSelectedSource Win AA
  let O:=actualOldReversePhysicalAllWindows432 (N:=N) step.L r
  have hF:0≤F:=by dsimp [F,actualOldNativeScheduledAllChannelRawOffsetPrice432];positivity
  have hJcap:0≤Jcap:=mul_nonneg hB (add_nonneg hF (mul_nonneg hB (mul_nonneg (by norm_num) hs.le)))
  have hJ:=actualOldNativeScheduledAllChannelWeightedFullSourceBound432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a b hδQ J steps κmin D0 v cut sites r tag UF dchart cfrozen χfrozen
    hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock ht hr hσ t A ht0 hA0 htc
    B hB hs hχ hSupport ρ hρ hRow hCol
  have hPrice:=actualOldNativeCanonicalRatioLinearFromWeightedFloor432 N M step.L step.hL hNM sites r hrLarge tree AA m ρ BW
    hm hm1 hρpos hBW hG hGR hGC j Jcap hJcap hJ ((Win).loc i)
  exact actualOldNativeRatioLinearPriceBound432 GG O j y hy (Win).loc i _ hPrice
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledAllChannelWeightedLinearRatioPrice432
