import ActualOrdinaryA0CurlCoarseGrad432
import ActualOrdinaryA0ComplexCellSeam432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
def actualOldNativeA0CurlCell432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(r:LiftVector)(p:HistMomentum):Matrix (HistFace 2) (Fin 4) ℂ:=
  ∑ l:HistAlias step.L,actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r • (histD1 (histAliasMomentum step.L p l)*actualRegularA0Alias S step p l)
theorem actualOldNativeA0CurlCellWard432 (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ)(r:LiftVector)(p:HistMomentum)(hp:ActualHistoryRealCube432 p):actualOldNativeA0CurlCell432 (actualOldDiagonalHistory432 steps) step r p*actualDualQCol432 p=0:=by
  unfold actualOldNativeA0CurlCell432
  rw [Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro l _
  rw [Matrix.smul_mul,actualOldOrdinaryA0CurlCoarseGrad432 steps step hκ hκ' p hp l,smul_zero]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0CurlCellWard432
