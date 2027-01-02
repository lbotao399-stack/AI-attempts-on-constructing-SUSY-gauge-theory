import Step05ActualNativeNumberedTensorForce432

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R J:Type}[Fintype R][Fintype J]
variable {k:ℕ}

theorem rawTopNativeTensorPolynomialScale432(T:R→(Fin k→J)→ℝ)(v:J→ℝ)(c:ℝ):
    rawTopNativeTensorPolynomial432 (fun r q=>c*T r q) v=c*rawTopNativeTensorPolynomial432 T v:=by
  unfold rawTopNativeTensorPolynomial432
  simp_rw [mul_assoc,Finset.mul_sum]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorPolynomialScale432
