import ActualOldNativeScheduledRegisteredStrongDefect432
import ActualOldNativeInputCarryBoundedDefect432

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
theorem actualOldNativeScheduledRegisteredBoundedCarry432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (hNM:N.val=step.L*M.val)
    (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)(ht:0≤v.tc)(hr:0<v.rsel)(hσ:(v.rsel⁻¹)≤η/2):
    (∀q:CC C,|carry (registeredOrdinaryInput S step row v U Ubar W Q R).eval q|≤BCap*v.tc) ∧
    (∀q:C,|defectEnergy (registeredOrdinaryInput S step row v U Ubar W Q R).eval q|≤3*DCap*BCap^2*v.tc^2):=by
  let Rates:=actualOldNativeScheduledFiveContourRates432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D0 hD0 hDen hBlock
  obtain ⟨hη,hKf,hKn,hKc,hKe,hKec,hMf,hMn,hN,hEf,hEc⟩:=Rates
  let X:=registeredOrdinaryInput S step row v U Ubar W Q R
  let Ellc:=restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step) (row).σout (row).cdout (row).outRoot)
  have hw:0≤WCap:=by unfold actualOldNativeLiftGeom432;positivity
  have hRowC:∀q:C,∀a:Fin 3,∑p:C×Fin 3,|X.ellc (q,a) p| * Real.exp (X.dc q p.1/X.rsel)≤WCap:=by
    intro q a
    have hh:=actualOldNativeSameCutWeightedRow432 Ellc η Kec (v.rsel⁻¹) hη hKec (by positivity) hσ hEc W (R/step.L) q.1 q.2 a
    simpa [Fintype.sum_prod_type,X,registeredOrdinaryInput,registeredOutEll,registeredFaceDistance,div_eq_mul_inv,mul_comm] using hh
  have hcarry:∀q:CC C,|carry X.eval q|≤BCap*v.tc:=fun q=>actualOldNativeInputCarryAllAbs432 X WCap hw ht hRowC q
  refine ⟨hcarry,?_⟩
  intro q
  have hd:0≤DCap:=by positivity
  have hb:0≤BCap*v.tc:=by positivity
  have hdef:=actualOldNativeInputDefectBoundFromCarry432 X DCap (BCap*v.tc) hd hb hcarry q
    (fun i a=>actualOldNativeScheduledRegisteredStrongDefect432 J steps step κmin D0 hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock hNM v U Ubar W Q R (q,i,a))
  convert hdef using 1 <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledRegisteredBoundedCarry432
