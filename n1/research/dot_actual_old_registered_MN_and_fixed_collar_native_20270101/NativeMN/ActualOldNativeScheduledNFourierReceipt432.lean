import ActualOldNativeScheduledNFromRootCell432
import ActualOldNativeC3ScheduledRootCell432
import ActualOldNativeC3ScheduledRootReality432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators Matrix.Norms.Elementwise
open MeasureTheory
theorem actualOldNativeScheduledNFourierReceipt432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2):
    ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualOrdinaryN (actualOldDiagonalHistory432 steps) step
        (actualOldNativeC3CompleteScheduledRow432 J step.J κmin D))):=by
  let v:=actualOldNativeC3ContourWidth432 J step.J κmin D
  let A:=actualOldNativeC3RootEntryCap432 J step.J κmin D
  have hRoot:=actualOldNativeC3ScheduledRootCell432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hD hDen hBlock
  have hv:0<v:=hRoot.1
  have hp0:(0:HistMomentum)∈actualHistoryComplexBox432 v:=by intro i;simp;exact ⟨by positivity,hv⟩
  let I:HistThree:=⟨{0,1,2},by decide⟩
  have hA0:0≤A:=(norm_nonneg _).trans (hRoot.2.2.1 0 hp0 I I)
  exact actualOldNativeScheduledNFromRootCell432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D v A hv hA0 hRoot.2.1 hRoot.2.2.1 hRoot.2.2.2
    (actualOldNativeC3ScheduledRootReality432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin hmin hκ hκs D hD hDen hBlock)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledNFourierReceipt432
