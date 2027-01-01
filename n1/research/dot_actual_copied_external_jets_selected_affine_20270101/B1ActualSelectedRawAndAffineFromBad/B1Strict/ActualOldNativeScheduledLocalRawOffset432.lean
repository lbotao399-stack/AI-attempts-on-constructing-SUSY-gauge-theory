import ActualOldNativeLocalCompactOffsetPrice432
import ActualOldNativeAllChannelPhysicalRowOutside432
import ActualOldNativeScheduledRegisteredSmallMismatch432
import ActualOldNativeInputSplitMismatch432
import ActualOldNativeSelectedCutRowLiteral432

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
local instance b1LocalSchedOffsetN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1LocalSchedOffsetM : NeZero M.val:=⟨M.ne_zero⟩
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
theorem actualOldNativeScheduledLocalRawOffset432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (hNM:N.val=step.L*M.val)
    (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)(ht:0≤v.tc)(hr:0<v.rsel)(hσ:(v.rsel⁻¹)≤η/2)
    (t A sF sN:ℝ)(ht0:0≤t)(hA0:0≤A)(htc:v.tc≤A*t)(hsF:0≤sF):
    (∀p:FC F,(∀f∈actualOldNativeAffineReachedFineFaces432 R p.1,
      chord ((registeredOrdinaryInput S step row v U Ubar W Q R).fineGroup f)≤sF)→
      |(registeredOrdinaryInput S step row v U Ubar W Q R).eval.fine p-
      pull (registeredOrdinaryInput S step row v U Ubar W Q R).eval (.inl p)|≤
        sF*(Real.sqrt (row).cdfine+EF)+(36*Kf*G*BCap*A)*t/(step.L:ℝ)^2)∧
    (∀p:BC (RegisteredBond M.val),chord ((registeredOrdinaryInput S step row v U Ubar W Q R).noiseGroup p.1)≤sN→
      |(registeredOrdinaryInput S step row v U Ubar W Q R).eval.noise p-
      pull (registeredOrdinaryInput S step row v U Ubar W Q R).eval (.inr p)|≤
        sN*Real.sqrt step.κ+(36*Kn*G*BCap*A)*t):=by
  let Rates:=actualOldNativeScheduledFiveContourRates432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D0 hD0 hDen hBlock
  obtain ⟨hη,hKf,hKn,hKc,hKe,hKec,hMf,hMn,hN,hEf,hEc⟩:=Rates
  let X:=registeredOrdinaryInput S step row v U Ubar W Q R
  let Ell:=restrictActualRealMomentum (actualEllSymbol S (row).σfine (row).cdfine (row).fineRoot)
  have hEF:0≤EF:=by unfold actualOldNativeFineEllCap432 actualOldNativeLiftGeom432;positivity
  have hRowF:∀q:F×Fin 3,∑p:F×Fin 3,|X.ell q p|≤EF:=by
    intro q
    have hh:=actualOldNativeSameCutRowCap432 Ell η Ke hη hKe hEf U R q.1.1 q.1.2 q.2
    simpa [Fintype.sum_prod_type,X,registeredOrdinaryInput,actualOldNativeFineEllCap432] using hh
  have hP:=actualOldNativeScheduledRegisteredPullBounds432 J steps step κmin D0 hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock hNM v U Ubar W Q R ht hr hσ t A ht0 hA0 htc

  constructor
  · intro p hRead
    have hZ:∀q:F×Fin 3,q.1∉actualOldNativeAffineReachedFineFaces432 R p.1→X.ell (p.1,p.2.2) q=0:=by
      intro q hq
      exact actualOldNativeAffineEllOutside432 Ell U R p.1 q.1 p.2.2 q.2 hq
    have hDir:=actualOldNativeLocalCompactFineRowAbs432 X p (actualOldNativeAffineReachedFineFaces432 R p.1)
      (by simp [actualOldNativeAffineReachedFineFaces432]) sF EF hsF hEF (hRowF (p.1,p.2.2)) hRead hZ
    exact (abs_sub _ _).trans (add_le_add hDir (hP.2.1 p))
  · intro p hRead
    exact (abs_sub _ _).trans (add_le_add (actualOldNativeLocalCompactNoiseRowAbs432 X p sN hRead) (hP.2.2 p))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledLocalRawOffset432
