import ActualOldNativeScheduledSelectedRawOffsetCoherent432
import ActualOldNativeSelectedNoiseDefectSharpFromBad432
import ActualOldNativeSelectedFineChordFromBad432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open MeasureTheory
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
open XuGap.ActualRepairCompatiblePair851
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option quotPrecheck false
variable {N M:ℕ+}
local instance b1SelectedRawSharpTCN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1SelectedRawSharpTCM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1SelectedRawSharpTCNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance b1SelectedRawSharpTCMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (r:ℝ)(tree:Link N.val→Bool)
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "X" h:arg =>actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
  a b hδQ steps row v V cut h
variable (P:ℕ)
local notation "Knoise"=>(1+50*(((step.L+8*P)/step.L+4:ℕ):ℝ))*(6*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2))
theorem actualOldNativeScheduledSelectedRawOffsetSharpFromBad432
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
    (rr:ActualOldNativeAllChannelInputRow432 N M)
    (hsel:(match rr.2 with | .inl (f,_,_)=>sf rr.1 f | .inr (e,_)=>sb rr.1 e)=true):
    |actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      a b hδQ steps row v V cut rr|≤
      (actualOldNativeScheduledSelectedRawOffsetPrice432 (step:=step) J κmin D0 1 A A (Knoise*A))*v.t:=by
  have hKn:0≤Knoise:=by positivity
  have hFine:∀h f,sf h f=true→∀g∈actualOldNativeAffineReachedFineFaces432 cut f,chord ((X h).fineGroup g)≤A*v.t:=by
    intro h f hs g hg
    exact (actualOldNativeSelectedFineChordFromBad432 (hNM:=hNM) T V
      (actualOldDiagonalHistory432 steps) row v U Q cut Sf Sn Bad r tree h f hs hBad ht hFineRadius g hg).trans htc
  have hNoise:∀h e,sb h e=true→chord ((X h).noiseGroup e)≤(Knoise*A)*v.t:=by
    intro h e hs
    have h0:=actualOldNativeSelectedNoiseDefectSharpFromBad432 (hNM:=hNM) T V
      (actualOldDiagonalHistory432 steps) row v U Q cut Sf Sn Bad axialDecode member decode δF δQ Cn a b hδQ
      r tree P hLift h e hs hBad ht hPeriod hNoiseRadius hSmall hPass
    have h':chord ((X h).noiseGroup e)≤Knoise*v.tc:=h0.trans_eq (by ring)
    exact h'.trans ((mul_le_mul_of_nonneg_left htc hKn).trans_eq (by ring))
  have hprice:=actualOldNativeScheduledSelectedRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ
    J steps κmin D0 v cut sites r tree hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock ht hr hσ
    v.t A (A*v.t) ((Knoise*A)*v.t) ht0 hA0 htc (by positivity) hFine hNoise rr hsel
  refine hprice.trans_eq ?_
  unfold actualOldNativeScheduledSelectedRawOffsetPrice432
  have hf:(A*v.t)*(Real.sqrt (row).cdfine+EF)+(36*Kf*Ggeom*BCap*A)*v.t/(step.L:ℝ)^2=
    (A*(Real.sqrt (row).cdfine+EF)+(36*Kf*Ggeom*BCap*A)/(step.L:ℝ)^2)*v.t:=by ring
  have hn:(Knoise*A*v.t)*Real.sqrt step.κ+(36*Kn*Ggeom*BCap*A)*v.t=
    ((Knoise*A)*Real.sqrt step.κ+(36*Kn*Ggeom*BCap*A))*v.t:=by ring
  simp only [mul_one,hf,hn,abs_mul,abs_of_nonneg ht0]
  ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledSelectedRawOffsetSharpFromBad432
