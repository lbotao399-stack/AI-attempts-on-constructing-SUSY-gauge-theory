import ActualOldNativeWindowDeterminantNumericalRole432
import ActualOldNativeDetLogSeries432
import ActualOldNativeDetRowNorm432
/-! Sum the same original covariance-tail resolved labels, in
the exact original order, to −(1/2) log det(A symCov).
No shifted word, no altered coefficients. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851
open scoped Matrix Matrix.Norms.Operator BigOperators
variable {I:Type}[Fintype I][DecidableEq I][Nonempty I]
theorem actualOldNativeCovarianceTailSignedLog432
    (A Aflat:Matrix (I×Fin 3) (I×Fin 3) ℝ)(O Oflat:NativeWindowRoster (I×Fin 3))
    (δ:ℝ)(hδ:0≤δ)(hδ1:δ<1)
    (hE:∀i,∑j,|(A*actualSymCovariance A O-1) i j|≤δ):
    (∑'k:ℕ,∑i:I×Fin 3,∑w:Fin k→I×Fin 3,
        actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.covarianceTail i k w))=
        -(1/2:ℝ)*Real.log ((A*actualSymCovariance A O).det):=by
  let E:=A*actualSymCovariance A O-1
  have hn:‖E‖<1:=(actualOldNativeDetRowNorm432 E δ hδ hE).trans_lt hδ1
  have hword(k:ℕ):
      (∑i:I×Fin 3,∑w:Fin k→I×Fin 3,
        actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.covarianceTail i k w))=
         -(1/2:ℝ)*((-1:ℝ)^k*Matrix.trace (E^(k+1))/(k+1)):=by
    simp only [actualFirstPhysicalDeterminantNegativeLog432,actualFirstDeterminantNegativeLog432]
    change (∑i:I×Fin 3,∑w:Fin k→I×Fin 3,-(-1:ℝ)^k/(2*(k+1:ℕ))*actualWindowOrderedWord432 E i i k w)=_
    simp_rw [←Finset.mul_sum,actualWindowOrderedWord_sum432]
    change -(-1:ℝ)^k/(2*(k+1:ℕ))*Matrix.trace (E^(k+1))= _
    push_cast
    have hk:(k:ℝ)+1≠0:=by positivity
    field_simp [hk] <;> ring
  simp_rw [hword,tsum_mul_left]
  have hId:1+E=A*actualSymCovariance A O:=by dsimp [E];abel
  rw [actualOldNativeDetLogSeries432 E hn,hId]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCovarianceTailSignedLog432
