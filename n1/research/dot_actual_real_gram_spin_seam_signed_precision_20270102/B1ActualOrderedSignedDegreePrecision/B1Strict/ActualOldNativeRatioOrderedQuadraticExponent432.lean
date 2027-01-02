import ActualOldNativeRatioOrderedSum432
/-! Exact original quadratic ratio exponent at one ordered degree
k+1, keeping first intermediate and every repeated occurrence.
No estimate or convergence assumption. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
theorem actualOldNativeRatioOrderedQuadraticDegree432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(z:I→ℝ)(k:ℕ)(i j':I):
    (∑x:G,∑p:Fin k→G,ratioExponent A O j β g loc z (.quadratic i j' x (List.ofFn p)))=
      β*(g:ℂ)^2/2*(((-(A*actualSymCovariance A O-1))^(k+1)*A) (loc i) (loc j'):ℂ)*
        (z i:ℂ)*(z j':ℂ):=by
  let E:=A*actualSymCovariance A O-1
  have he:=actualOldNativeRatioOrderedPowerSum432 A E (k+1) (loc i) (loc j')
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (k+1)=>G)),Fintype.sum_prod_type] at he
  simp_rw [List.ofFn_succ] at he
  have hsum:(∑x:G,∑p:Fin k→G,(actualRatioChain A E (loc i) (loc j') (x::List.ofFn p):ℂ))=
    (((-E)^(k+1)*A) (loc i) (loc j'):ℂ):=by exact_mod_cast he
  simp_rw [actualOldNativeRatioQuadraticExact432]
  change (∑x:G,∑p:Fin k→G,β*(g:ℂ)^2/2*
    (actualRatioChain A E (loc i) (loc j') (x::List.ofFn p):ℂ)*(z i:ℂ)*(z j':ℂ))=_
  simp_rw [←Finset.sum_mul,←Finset.mul_sum]
  rw [hsum]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioOrderedQuadraticDegree432
