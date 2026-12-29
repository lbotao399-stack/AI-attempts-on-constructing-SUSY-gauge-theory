import XuGap.ActualCommonLorentzCentralFull
noncomputable section
open Set
open scoped SchwartzMap
namespace XuGap

def actualLorentzProfile (g:Momentum≃ₗ[ℝ]Momentum) (f:SpaceTest):SpaceTest:=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ g.symm.toContinuousLinearEquiv f

@[simp] theorem actualLorentzProfile_apply (g:Momentum≃ₗ[ℝ]Momentum) (f:SpaceTest) (x:Momentum):
    actualLorentzProfile g f x=f (g.symm x):=rfl

theorem actualLorentzProfile_compact (g:Momentum≃ₗ[ℝ]Momentum) (f:SpaceTest)
    (hf:HasCompactSupport (⇑f:Momentum→ℂ)):
    HasCompactSupport (⇑(actualLorentzProfile g f):Momentum→ℂ):=by
  let G:=g.toContinuousLinearEquiv
  have hc : IsCompact (G '' tsupport f):=hf.image G.continuous
  unfold HasCompactSupport
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  intro x hx
  have hh:f (g.symm x)≠0:=by
    exact hx
  exact ⟨g.symm x,subset_closure hh, g.apply_symm_apply x⟩

#print axioms XuGap.actualLorentzProfile_apply
#print axioms XuGap.actualLorentzProfile_compact
end XuGap
