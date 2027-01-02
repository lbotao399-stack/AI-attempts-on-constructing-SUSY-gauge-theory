import Step05ActualNativeTensorSubstitution432
import Step05ActualNativeNumberedTensorForce432

/-! Exact numbered tensor substitution through a finite actual matrix.
The polynomial identity retains the full ordered slots and products;
the corresponding root and pin weighted inequalities are in the
existing physical substitution receiver. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
variable {R I J:Type}[Fintype R][Fintype I][Fintype J]

theorem rawTopNativeTensorSubstitutionPolynomial432{k:ℕ}(T:R→(Fin k→I)→ℝ)(A:Matrix I J ℝ)(v:J→ℝ):
    rawTopNativeTensorPolynomial432 T (A*ᵥv)=
      rawTopNativeTensorPolynomial432 (rawTopNativeTensorSubst432 T A) v:=by
  classical
  unfold rawTopNativeTensorPolynomial432 rawTopNativeTensorSubst432
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.mulVec,dotProduct]
  simp_rw [Fintype.prod_sum,Finset.mul_sum,Finset.sum_mul,Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorSubstitutionPolynomial432
