import ActualOldNativeCoarseBoxActualFrameAt432
import ActualOldNativeCoarseBoxAbsoluteLocalPrice432
import ActualOldNativeCoarseBoxActualFrameGeometry432
import ActualOldNativeScheduledCoarseBoxAbsolutePrice432
import ActualOldNativeCoarseBoxAbsolutePrice432
import ActualOldNativeScheduledFiveContourRates432
import ActualOldNativeSameCutRowCap432
import ActualOldNativeSamePhysicalRows432

/-! Actual strong/rough anchor universal scheduled physical defect
price by exact same literal before-L Fourier rows. No weak read,
flat Gram, local cap or altered selector needed. -/
noncomputable section
set_option maxHeartbeats 250000
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
open XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
open XuGap.ActualAffectedNativeCoarseSource851
open scoped BigOperators Matrix
open MeasureTheory
open XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C"=>RegisteredFace M.val
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
variable (κmin D0:ℝ)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J step.J κmin D0
local notation "η"=>actualOldNativeScheduledFiveRate432 J step.J κmin D0
local notation "Kf"=>actualOldNativeScheduledMfCap432 J step.J κmin D0
local notation "Kn"=>actualOldNativeScheduledMnCap432 J step.J κmin D0
local notation "Kc"=>actualOldNativeScheduledNCap432 J step.J κmin D0
local notation "Ke"=>actualOldHistUniformEllCap432 J κmin row
local notation "Kec"=>actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J step.J κmin D0)
local notation "G"=>actualOldNativeLiftGeom432 η
local notation "H"=>actualOldNativeLiftGeom432 (η/2)
local notation "A0"=>G*H*(5184*Kf^2+1728*Kn^2+6912*Kc^2)*(2/η+2)
local notation "B0"=>G*H*(5184*Real.exp η*Kf^2+1728*Kn^2+6912*Kc^2)
local notation "S"=>actualOldDiagonalHistory432 steps


local notation "WCap"=> (3*(Fintype.card HistTwo:ℝ)*Kec)*H
local notation "BCap"=>Real.sqrt (row).cdout+WCap
local notation "DCap"=>1+G^2*(1296*Kf^2+432*Kn^2+1728*Kc^2)
local notation "EC"=> (3*(Fintype.card HistTwo:ℝ)*Kec)*G

local notation "Cr"=>max (Real.sqrt (row).cdout) EC
local notation "Cc"=>Real.sqrt (row).cdout+EC
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T0:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
variable (p Kbox:ℕ)(eP:I≃ActualStationaryRectPoint432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T0.lift i)
include hLift
local notation "Dbox"=>(Kbox+2)
local notation "kk"=>(4*(2/δQ)*(2*actualOldFrameBoxConstant432 Kbox Cn+4*(Kbox:ℝ))*((step.L:ℝ)^2)⁻¹)

theorem actualOldNativeScheduledCoarseBoxAbsoluteLocalFromActualGeometry432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (hNM:N.val=step.L*M.val)
    (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
    (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδ:0<δQ)(hδ1:δQ<1)(hCn:0≤Cn)
    (hp:0<p)(hLarge:p+2*step.L≤N.val)(hSize:p+2*step.L≤Kbox*step.L)
    (hMem:∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T0.member d)
    (hQ:Q=rawPredictor432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T0 axialDecode member decode δF δQ Cn) U a b hδ1.le)
    (Sf:Finset F)(Sn:Finset B){Flag:Type}[Fintype Flag][DecidableEq Flag]
    (flag:Flag→NativeSite M.val)(Bad:Finset Flag)(r:ℝ)
    (A:ActualInnerComponent (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q R) step.L flag Sf Sn Bad) r)
    (Aff:Finset C)(hAff:Aff⊆actualOldNativeInnerAssignedFaces432 S step row v U Ubar W Q R flag Sf Sn Bad r A)
    (hElig:∀q:C×(Fin 2×Fin 3),q.1∈Aff→∀z:C×Fin 3,coarseCoef (registeredOrdinaryInput S step row v U Ubar W Q R) z q≠0→
      ∀k:Fin 4,let y:=actualOldNativeCoarseBoundaryVertex432 z.1 k
      ¬ rawSiteOK432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T0 axialDecode member decode δF δQ Cn) U y →
      rawSiteEligible432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T0 axialDecode member decode δF δQ Cn) U y (a y))
    (χ:ℝ→ℝ)(aF aN t T:ℝ)
    (hr0:0≤r)(hR:((R/step.L:ℕ):ℝ)+Dbox≤18*r)(hN:((R/step.L:ℕ):ℝ)+1≤18*r)
    (haF:0<aF)(haN:0<aN)(ht0:2*aF≤t)(hT:2*aN≤T)(hχ:∀z,4≤z→χ z=0)
    (h:actualOldNativeOriginalSectorProduct432 S step row v U Ubar W Q R Sf Sn χ aF aN≠0)
    (hm:1<M.val):
    let X:=registeredOrdinaryInput S step row v U Ubar W Q R
    let Af:=actualOldNativeInnerFineComponent432 S step row v U Ubar W Q R flag Sf Sn Bad r A
    let An:=actualOldNativeInnerNoiseComponent432 S step row v U Ubar W Q R flag Sf Sn Bad r A
    ∑q∈Aff,∑i:Fin 2,∑a:Fin 3,|X.eval.coarse (q,i,a)|≤
      (t*(Cr*(kk*(6*(step.L:ℝ)^4*(2*(Dbox:ℝ)+1)^4)))+T*(Cr*4))*(6*(Aff.card:ℝ))+
      (Cc*(18*kk*(2*(Dbox:ℝ)+1)^4))*(∑p∈Af.filter (fun p=>t<chord (X.fineGroup p)),chord (X.fineGroup p))+
      (Cc*1458)*(∑b∈An.filter (fun b=>T<chord (X.noiseGroup b)),chord (X.noiseGroup b)):=by
  classical
  have hBox:∀q:C×(Fin 2×Fin 3),q.1∈Aff→∀z:C×Fin 3,coarseCoef (registeredOrdinaryInput S step row v U Ubar W Q R) z q≠0→
      chord ((registeredOrdinaryInput S step row v U Ubar W Q R).coarseGroup z.1)≤
      (∑p∈actualOldNativeRegisteredFineBox432 step.L Dbox z.1,kk*chord ((registeredOrdinaryInput S step row v U Ubar W Q R).fineGroup p))+
      ∑b∈actualOldNativeCoarseBoundarySet432 z.1,chord ((registeredOrdinaryInput S step row v U Ubar W Q R).noiseGroup b):=by
    intro q hq z hz
    rw [hQ]
    exact actualOldNativeCoarseBoxActualFrameAt432 (hNM:=hNM) T0 axialDecode member decode δF δQ Cn S row v U Ubar W R a b hδ1 p Kbox eP hLift hp (by omega) hδ hm hCn hLarge hSize hMem z.1 (hElig q hq z hz)
  have hk:0≤(kk:ℝ):=by unfold actualOldFrameBoxConstant432;positivity
  have hR':((R/step.L:ℕ):ℝ)+((Kbox+2:ℕ):ℝ)≤18*r:=by simpa only [Nat.cast_add,Nat.cast_ofNat] using hR
  let Rates:=actualOldNativeScheduledFiveContourRates432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D0 hD0 hDen hBlock
  obtain ⟨hη,hKf,hKn,hKc,hKe,hKec,hMf,hMn,hNRate,hEf,hEc⟩:=Rates
  let X:=registeredOrdinaryInput S step row v U Ubar W Q R
  let Ellc:=restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step) (row).σout (row).cdout (row).outRoot)
  have hEC:0≤EC:=by unfold actualOldNativeLiftGeom432;positivity
  have hRowC:∀q:C,∀a:Fin 3,∑z:C×Fin 3,|X.ellc (q,a) z|≤EC:=by
    intro q a
    have hh:=actualOldNativeSameCutRowCap432 Ellc η Kec hη hKec hEc W (R/step.L) q.1 q.2 a
    simpa [Fintype.sum_prod_type,X,registeredOrdinaryInput,registeredOutEll] using hh
  have hColC:∀z:C×Fin 3,∑q:C×Fin 3,|X.ellc q z|≤EC:=by
    intro z
    have hh:=actualOldNativeSameCutColumnCap432 Ellc η Kec hη hKec hEc W (R/step.L) z.1.1 z.1.2 z.2
    simpa [Fintype.sum_prod_type,X,registeredOrdinaryInput,registeredOutEll] using hh
  simpa only [registeredOrdinaryInput,Nat.cast_add,Nat.cast_ofNat] using actualOldNativeCoarseBoxAbsoluteLocalPrice432 S step row v U Ubar W Q R Sf Sn flag Bad r A Aff hAff χ aF aN t T Dbox kk EC EC hr0 hR' hN haF haN ht0 hT hχ h hNM hm hk hEC hEC hRowC hColC hBox

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledCoarseBoxAbsoluteLocalFromActualGeometry432
