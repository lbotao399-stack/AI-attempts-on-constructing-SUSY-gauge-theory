import ActualOldNativeDefectTightWeakBall432
import ActualOldNativeScheduledCenteredDefectFromPhysicalRead432

/-! Actual scheduled local selected physical defect from a true
output-radius coarse and copied-fine stored-link weak ball.
No global weak field and no independent flat/contour bank. -/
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

theorem actualOldNativeScheduledCenteredDefectFromWeakBall432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (hNM:N.val=step.L*M.val)
    (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R r D:ℕ)
    (hRf:step.L*r≤R)(hRc:r≤R/step.L)
    (q:CC C)(δ:ℝ)(hδ:0≤δ)(hD:R/step.L+r+2≤D)
    (hFine:∀e∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q.1.1) D,chord (Ubar e)≤δ)
    (hCoarse:∀e∈actualOldCoarseWeakSet432 (M:=M) (toNativeSite q.1.1) D,chord (W e)≤δ):
    ∑p:CC C,|defectMatrix (registeredOrdinaryInput S step row v U Ubar W Q R).eval q p|≤
      A0*δ*step.L+B0*Real.exp (-(η/2)*(r:ℝ)):=by
  have hDiv:(step.L*r)/step.L=r:=Nat.mul_div_cancel_left _ step.hL
  have hRead:=actualOldDefectReadGeometryFromWeakBall432 step steps row v U Ubar W Q R (step.L*r) r
    hNM hRf hRc q D (by rw [hDiv]; exact hD) (by omega) δ hFine hCoarse
  exact actualOldNativeScheduledCenteredDefectFromPhysicalRead432 J steps step κmin D0 hA hJ hOdd hL hK hJK hKJ
    hmin hκ hκs hD0 hDen hBlock hNM v U Ubar W Q R r hRf hRc q δ hδ hRead

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledCenteredDefectFromWeakBall432
