import ActualOldNativeStraightFineCenterPhase432
import ActualOldNativeOrderedBoxPhase432
import ActualOldNativeWaveEndpointCore432
import ActualOldNativeStraightPhaseCore432
import ActualOldNativeOrderedStraightFactor432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualRepairCompatiblePair851
open XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualPhysicalFlatSymbolEntry851
set_option maxHeartbeats 250000
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
/-- Literal centered J-fold ordered mean and positive length-L path
occurrence, retaining every ordered sample. -/
def actualOldNativeStraightLinear432 (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (A:Site N.val→Fin 4×Fin 3→ℂ)(y:Site M.val)(i:Fin 4)(c:Fin 3):ℂ:=
  (1/(step.L:ℂ)^(4*step.J))*∑d:ActualA0NativeOrderedDraw432 step.L step.J,∑j:Fin step.L,
    A (endSigned (fineCenter step.L step.hL hNM y)
      (canonicalRoute (actualA0NativeOrderedDrawOffset432 step.L step.J d+Pi.single i (j.val:ℤ)))) (i,c)


theorem actualOldNativeStraightLinearRead432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (A:Site N.val→Fin 4×Fin 3→ℂ)(y:Site M.val)(i:Fin 4)(c:Fin 3)
    (P v:ℂ)(k:HistMomentum)
    (hRead:∀(d:ActualA0NativeOrderedDraw432 step.L step.J)(j:Fin step.L),
      A (endSigned (fineCenter step.L step.hL hNM y)
        (canonicalRoute (actualA0NativeOrderedDrawOffset432 step.L step.J d+Pi.single i (j.val:ℤ)))) (i,c)=
      P*Complex.exp (Complex.I*∑u:Fin 4,k u*(actualA0NativeOrderedDrawOffset432 step.L step.J d u:ℂ))*
      Complex.exp (Complex.I*(j.val:ℂ)*k i)*v):
    actualOldNativeStraightLinear432 step hNM A y i c=P*(histFilter step.L step.J k i*v):=by
  unfold actualOldNativeStraightLinear432
  let W:=fun d:ActualA0NativeOrderedDraw432 step.L step.J=>Complex.exp (Complex.I*
    ∑u:Fin 4,k u*(actualA0NativeOrderedDrawOffset432 step.L step.J d u:ℂ))
  let H:=fun j:Fin step.L=>Complex.exp (Complex.I*(j.val:ℂ)*k i)
  let b:ℂ:=1/(step.L:ℂ)^(4*step.J)
  change b*_ = P*(histBox step.L k^step.J*(∑j,H j)*v)
  calc
    _=b*(∑d:ActualA0NativeOrderedDraw432 step.L step.J,∑j:Fin step.L,P*W d*H j*v):=by
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro j _
      exact hRead d j
    _=P*(b*(∑d:ActualA0NativeOrderedDraw432 step.L step.J,W d))*(∑j,H j)*v:=
      actualOldNativeOrderedStraightFactor432 P b v W H
    _=_:=by
      have hb:b*(∑d:ActualA0NativeOrderedDraw432 step.L step.J,W d)=histBox step.L k^step.J:=
        actualOldNativeOrderedBoxPhase432 step.L step.J step.hL k
      rw [hb]
      ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStraightLinearRead432
