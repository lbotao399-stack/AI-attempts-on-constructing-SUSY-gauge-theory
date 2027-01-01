import ActualOldNativeRegisteredRoughMismatchContour432
import ActualOldNativeScheduledFiveContourRates432

/-! Actual all-q original rough physical mismatch from the same literal
before-L scheduled contours.  No local weak read or independent row cap. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
open MeasureTheory
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
variable (κmin D:ℝ)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "η"=>actualOldNativeScheduledFiveRate432 J step.J κmin D
local notation "Kf"=>actualOldNativeScheduledMfCap432 J step.J κmin D
local notation "Kn"=>actualOldNativeScheduledMnCap432 J step.J κmin D
local notation "Kc"=>actualOldNativeScheduledNCap432 J step.J κmin D
local notation "Ke"=>actualOldHistUniformEllCap432 J κmin row
local notation "Kec"=>actualOldHistUniformEllCap432 step.J κmin (actualOldNativeScheduledOutEllRow432 J step.J κmin D)

theorem actualOldNativeScheduledRoughMismatch432
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2)
    (hNM:N.val=step.L*M.val)
    (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
    (q:CC (RegisteredFace M.val)):
    let X:=registeredOrdinaryInput S step row v U Ubar W Q R
    |(X.M.transpose *ᵥ eAll X.eval) q-X.eval.coarse q|≤
      actualOldNativeRegisteredRoughMismatchCap432 step row η Kf Kn Ke Kec := by
  obtain ⟨hη,hKf,hKn,hKc,hKe,hKec,hMf,hMn,hN,hEf,hEc⟩:=
    actualOldNativeScheduledFiveContourRates432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin hmin hκ hκs D hD hDen hBlock
  exact actualOldNativeRegisteredRoughMismatchContour432 (N:=N) (M:=M) steps step row v U Ubar W Q R
    η Kf Kn Ke Kec hη hKf hKn hKe hKec hMf hMn hEf hEc hNM q

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledRoughMismatch432
