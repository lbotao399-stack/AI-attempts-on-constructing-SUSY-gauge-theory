import ActualOldNativeA0CurlCellWard432
import ActualOldNativeA0OrderedFineDifferenceCap432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
theorem actualOldNativeA0CurlCellDiffRead432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(r:LiftVector)(p:HistMomentum)(I:HistFace 2)(j:Fin 4):
 actualOldNativeA0CurlCell432 S step r p I j = ∑ i:Fin 4,∑ a:Fin 4,(actualHistD1Coeff432 I i a:ℂ)*actualOldA0OrderedFineDiff432 [a] (fun r=>actualA0ComplexCellSymbol432 S step r p) r i j:=by
  unfold actualOldNativeA0CurlCell432
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,actualHistD1CoeffRead432,actualOldA0OrderedFineDifference432,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro l _
  ring
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0CurlCellDiffRead432
