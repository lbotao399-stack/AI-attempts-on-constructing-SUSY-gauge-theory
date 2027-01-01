import ActualOldNativeWindowDeterminantNumericalRole432
import ActualOldNativeDetTailOrderedIntegralPrice432
/-! Exact original resolved window grade sum equals the integral
of its signed power. Finite x,w, same order and repeated labels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
variable {I:Type}[Fintype I][DecidableEq I]
local notation "G"=>I×Fin 3
theorem actualOldNativeDetWindowSignedGrade432
    (A B:Matrix G G ℝ)(O P:NativeWindowRoster G)(ref:Bool)(i:G)(k:ℕ)
    (hWord:∀x:G,∀w:Fin k→G,IntegrableOn (fun u:ℝ=>actualFirstWindowResolventWord432
      (if ref then B else A) (if ref then P else O) u i x k w) (Ioi 0)):
    (∑x:G,∑w:Fin k→G,
      actualFirstPhysicalDeterminantNegativeLog432 A B O P (.windowTail ref i x k w))=
      (if ref then (1/2:ℝ) else -(1/2:ℝ))*
        (∫u in Ioi (0:ℝ),(-1:ℝ)^(k+1)*
          (actualRtilde (if ref then B else A) (if ref then P else O) u *
            (actualDefect (if ref then B else A) (if ref then P else O) u)^(k+1)) i i):=by
  simp only [actualFirstPhysicalDeterminantNegativeLog432,actualFirstDeterminantNegativeLog432]
  let C:=if ref then B else A
  let W:=if ref then P else O
  have hsum:(∑x:G,∑w:Fin k→G,∫u in Ioi (0:ℝ),actualFirstWindowResolventWord432 C W u i x k w)=
      ∫u in Ioi (0:ℝ),∑x:G,∑w:Fin k→G,actualFirstWindowResolventWord432 C W u i x k w:=by
    have hInner(x:G):(∑w:Fin k→G,∫u in Ioi (0:ℝ),actualFirstWindowResolventWord432 C W u i x k w)=
        ∫u in Ioi (0:ℝ),∑w:Fin k→G,actualFirstWindowResolventWord432 C W u i x k w:=by
      exact (integral_finsetSum Finset.univ (fun w _=>hWord x w)).symm
    simp_rw [hInner]
    exact (integral_finsetSum Finset.univ (fun x _=>integrable_finset_sum _ fun w _=>hWord x w)).symm
  simp_rw [←Finset.mul_sum]
  change _*(∑x:G,∑w:Fin k→G,∫u in Ioi (0:ℝ),actualFirstWindowResolventWord432 C W u i x k w)=_
  rw [hsum]
  simp_rw [actualFirstWindowResolventWord_sum432,integral_const_mul]
  cases ref <;> simp [C,W] <;> ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowSignedGrade432
