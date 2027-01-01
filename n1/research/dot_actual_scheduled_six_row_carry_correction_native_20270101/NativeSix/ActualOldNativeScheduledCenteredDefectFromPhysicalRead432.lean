import ActualOldCenteredDefectSplitNumericFromContour432
import ActualOldNativeScheduledFiveContourRates432
import ActualOldNativeScheduledUncutPhysicalMNComplete432
import ActualOldNativeSplitDefectBeforeLBudget432

/-! Literal original before-L scheduled local defect, consuming the
same actual five contour rates and uncut physical M/N Gram. Rows and all contour rates from the
same scheduled history and actual C3 root. No independent hFlat,
hRate. Literal five physical selected read receipts remain explicit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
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

theorem actualOldNativeScheduledCenteredDefectFromPhysicalRead432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (hNM:N.val=step.L*M.val)
    (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R r:ℕ)
    (hRf:step.L*r≤R)(hRc:r≤R/step.L)
    (q:CC C)(δ:ℝ)(hδ:0≤δ)
    (hRead:ActualOldDefectLocalPhysicalRead432 steps step row v U Ubar W Q R (step.L*r) r δ q):
    ∑p:CC C,|defectMatrix (registeredOrdinaryInput S step row v U Ubar W Q R).eval q p|≤
      A0*δ*step.L+B0*Real.exp (-(η/2)*(r:ℝ)):=by
  let Rates:=actualOldNativeScheduledFiveContourRates432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D0 hD0 hDen hBlock
  have hFlat:=actualOldNativeScheduledUncutPhysicalMNComplete432 (N:=N) (M:=M) J steps step
    hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs D0 hD0 hDen hBlock hNM
  obtain ⟨hη,hKf,hKn,hKc,hKe,hKec,hMf,hMn,hN,hEf,hEc⟩:=Rates
  have hNum:=actualOldCenteredDefectSplitNumericFromContour432 steps step row v U Ubar W Q
    R (step.L*r) r η Kf Kn Kc δ hη hKf hKn hKc hMf hMn hN hδ hNM hRf hRc hFlat q hRead
  have hL1:1≤(step.L:ℝ):=by exact_mod_cast step.hL
  have hBudget:=actualOldNativeSplitDefectBeforeLBudget432 η Kf Kn Kc G H step.L δ r
    hη hKf hKn hKc (by unfold actualOldNativeLiftGeom432;positivity)
    (by unfold actualOldNativeLiftGeom432;positivity) hL1 hδ
  apply hNum.trans
  simpa [actualOldWeakMixedCap432,actualOldWeakSameCap432,Nat.cast_mul] using hBudget

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledCenteredDefectFromPhysicalRead432
