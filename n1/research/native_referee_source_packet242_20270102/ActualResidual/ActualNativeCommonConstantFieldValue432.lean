import ActualNativeBareProjectionFieldBudget432
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {I J Read:Type}
theorem actualNativeCommonConstantFieldValue432(A:ActualCountableColorPath I J Read)
    (g:∀i j,A.Path i j→ActualColorBlock)(P:ActualNativeCommonPathJetEnvelope432 A)
    (h:∀i j p c d,‖g i j p c d‖≤P.e0 i j p c d):
    ActualNativeCommonFieldJetBound432 A (fun i j p (_:ℝ)=>g i j p) P Set.univ:=by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j p c d
    exact contDiff_const
  · intro i j p c d x hx
    exact h i j p c d
  · intro i j p c d x hx u hu
    simpa only [deriv_const,norm_zero] using P.pos1 i j p c d
  · intro i j p c d x hx u hu
    simpa [iteratedDeriv_const] using P.pos2 i j p c d
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeCommonConstantFieldValue432
