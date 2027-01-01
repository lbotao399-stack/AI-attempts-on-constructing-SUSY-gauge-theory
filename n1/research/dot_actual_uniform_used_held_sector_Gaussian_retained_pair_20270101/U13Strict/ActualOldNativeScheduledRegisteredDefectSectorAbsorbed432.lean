import ActualOldNativeScheduledRegisteredBoundedCarry432
import ActualOldNativeAffectedSectorAbsorbed432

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
open XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C"=>RegisteredFace M.val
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
theorem actualOldNativeScheduledRegisteredDefectSectorAbsorbed432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (hNM:N.val=step.L*M.val)
    (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)(ht:0≤v.tc)(hr:0<v.rsel)(hσ:(v.rsel⁻¹)≤η/2)
    (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
    (χ:ℝ→ℝ)(aF aN:ℝ)
    {Flag:Type}[Fintype Flag][DecidableEq Flag]
    (flag:Flag→NativeSite M.val)(Bad:Finset Flag)(r:ℝ)
    (A:ActualInnerComponent (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q R) step.L flag Sf Sn Bad) r)
    (ρ T ε:ℝ)(hr0:0≤r)(hρ:ρ≤r)(haF:0<aF)(haN:0<aN)(hTF:2*aF≤T)(hTN:2*aN≤T)
    (hχ:∀z,4≤z→χ z=0)
    (h:actualOldNativeOriginalSectorProduct432 S step row v U Ubar W Q R Sf Sn χ aF aN≠0)
    (hT:0<T)(htT:v.tc≤T)(hε:0≤ε)
    (hSmall:24*(3*DCap*BCap^2)*((2*⌊ρ⌋₊+1:ℕ):ℝ)^4*(v.tc/T)≤ε):
    let X:=registeredOrdinaryInput S step row v U Ubar W Q R
    let assigned:=actualOldNativeInnerAssignedFaces432 S step row v U Ubar W Q R flag Sf Sn Bad r A
    let fineComponent:=actualOldNativeInnerFineComponent432 S step row v U Ubar W Q R flag Sf Sn Bad r A
    let noiseComponent:=actualOldNativeInnerNoiseComponent432 S step row v U Ubar W Q R flag Sf Sn Bad r A
    let rough:=assigned\actualOldNativeCanonicalWeakFaceRoster432 S step row v U Ubar W Q R ρ T
    let largeFine:=fineComponent∩actualOldNativeVeryLargeFine432 S step row v U Ubar W Q R T
    let largeNoise:=noiseComponent∩actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q R T
    (∑q∈rough,|defectEnergy X.eval q|)≤ε*((∑p∈largeFine,v.tc*chord (X.fineGroup p))+
      ∑p∈largeNoise,chord (X.noiseGroup p)^2):=by
  classical
  intro X assigned fineComponent noiseComponent rough largeFine largeNoise
  have hpair:=actualOldNativeScheduledRegisteredBoundedCarry432 J steps step κmin D0 hA hJ hOdd hL hK hJK hKJ hmin hκ hκs hD0 hDen hBlock hNM v U Ubar W Q R ht hr hσ
  have hD:0≤3*DCap*BCap^2:=by positivity
  have hSum:(∑q∈rough,|defectEnergy X.eval q|)≤(3*DCap*BCap^2)*v.tc^2*(rough.card:ℝ):=by
    calc
      _≤∑q∈rough,(3*DCap*BCap^2)*v.tc^2:=Finset.sum_le_sum (fun q _=>hpair.2 q)
      _=_:=by simp;ring
  exact hSum.trans (actualOldNativeAffectedSectorAbsorbed432 S step row v U Ubar W Q R Sf Sn χ aF aN flag Bad r A
    ρ T v.tc (3*DCap*BCap^2) ε hr0 hρ haF haN hTF hTN hχ h ht hT htT hD hε hSmall)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledRegisteredDefectSectorAbsorbed432
