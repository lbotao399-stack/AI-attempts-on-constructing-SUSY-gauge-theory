import ActualOldNativeScheduledRegisteredBoundedCarry432
import ActualOldNativeInputSplitMismatch432
import ActualOldNativeRegisteredRoughMismatchContour432

/-! Actual strong/rough anchor universal scheduled physical defect
price by exact same literal before-L Fourier rows. No weak read,
flat Gram, local cap or altered selector needed. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators Matrix
open MeasureTheory
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C"=>RegisteredFace M.val
local notation "F"=>RegisteredFace N.val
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
local notation "EF"=>actualOldNativeFineEllCap432 η Ke
local notation "EC"=>actualOldNativeFineEllCap432 η Kec
local notation "MC"=>actualOldNativeMColCap432 step.L η Kf Kn
theorem actualOldNativeScheduledRegisteredSmallMismatch432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (hNM:N.val=step.L*M.val)
    (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)(ht:0≤v.tc)(hr:0<v.rsel)(hσ:(v.rsel⁻¹)≤η/2)
    (t A Ncap Ccap:ℝ)(ht0:0≤t)(hA0:0≤A)(hNcap:0≤Ncap)(hCcap:0≤Ccap)(htc:v.tc≤A*t):
    ∀q:C,|actualOldNativeSmallMismatch432 (registeredOrdinaryInput S step row v U Ubar W Q R)
      t (Ncap*t) (Ccap*t) q|≤
      (6*BCap*A*(MC*((Real.sqrt (row).cdfine+EF)+Real.sqrt step.κ*Ncap)+(Real.sqrt (row).cdout+EC)*Ccap))*t^2:=by
  let Rates:=actualOldNativeScheduledFiveContourRates432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D0 hD0 hDen hBlock
  obtain ⟨hη,hKf,hKn,hKc,hKe,hKec,hMf,hMn,hN,hEf,hEc⟩:=Rates
  let X:=registeredOrdinaryInput S step row v U Ubar W Q R
  let Ell:=restrictActualRealMomentum (actualEllSymbol S (row).σfine (row).cdfine (row).fineRoot)
  let Ellc:=restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step) (row).σout (row).cdout (row).outRoot)
  let Mn:=restrictActualRealMomentum (actualOrdinaryMn S step row)
  have hEF:0≤EF:=by unfold actualOldNativeFineEllCap432 actualOldNativeLiftGeom432;positivity
  have hEC:0≤EC:=by unfold actualOldNativeFineEllCap432 actualOldNativeLiftGeom432;positivity
  have hMC:0≤MC:=by unfold actualOldNativeMColCap432 actualOldNativeLiftGeom432;positivity
  have hBC:0≤BCap:=by unfold actualOldNativeLiftGeom432;positivity
  have hRowF:∀q:F×Fin 3,∑p:F×Fin 3,|X.ell q p|≤EF:=by
    intro q
    have hh:=actualOldNativeSameCutRowCap432 Ell η Ke hη hKe hEf U R q.1.1 q.1.2 q.2
    simpa [Fintype.sum_prod_type,X,registeredOrdinaryInput,actualOldNativeFineEllCap432] using hh
  have hRowC:∀q:C×Fin 3,∑p:C×Fin 3,|X.ellc q p|≤EC:=by
    intro q
    have hh:=actualOldNativeSameCutRowCap432 Ellc η Kec hη hKec hEc W (R/step.L) q.1.1 q.1.2 q.2
    simpa [Fintype.sum_prod_type,X,registeredOrdinaryInput,registeredOutEll,actualOldNativeFineEllCap432] using hh
  have hCol:∀q:CC C,∑p:InputRow F (RegisteredBond M.val),|X.M p q|≤MC:=by
    intro q
    have hf:=actualOldNativeSelectedMfColLiteral432 (N:=N) (M:=M) S step row Ubar R η Kf hη hKf hMf hNM q
    have hn:=actualOldNativeSelectedNoiseCutColLiteral432 (M:=M) Mn η Kn hη hKn hMn W (R/step.L) q
    rw [Fintype.sum_sum_type];exact add_le_add hf hn
  have hc:= (actualOldNativeScheduledRegisteredBoundedCarry432 J steps step κmin D0 hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock hNM v U Ubar W Q R ht hr hσ).1
  have hc':∀q:CC C,|carry X.eval q|≤BCap*A*t:=fun q=>(hc q).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left htc hBC)
  intro q
  have hb:=actualOldNativeSmallMismatchAbs432 X t (Ncap*t) (Ccap*t) EF EC MC (BCap*A*t)
    ht0 (by positivity) (by positivity) hEF hEC hMC (by positivity) hRowF hRowC hCol hc' q
  change |actualOldNativeSmallMismatch432 X t (Ncap*t) (Ccap*t) q|≤6*(BCap*A*t)*(MC*((Real.sqrt (row).cdfine+EF)*t+Real.sqrt step.κ*(Ncap*t))+(Real.sqrt (row).cdout+EC)*(Ccap*t)) at hb
  exact hb.trans (le_of_eq (by ring))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledRegisteredSmallMismatch432
