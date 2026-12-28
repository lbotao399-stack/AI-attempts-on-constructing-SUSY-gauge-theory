import XuGap.ContinuumDomain
noncomputable section
open MeasureTheory Set Topology
open scoped SchwartzMap InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {R:UnitResolution H} (F:ContinuumFields R ι)
def actualCompConjugated (f:SpaceTest):SpaceTest:=
  SchwartzMap.bilinLeftCLM ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)
    (Function.HasTemperateGrowth.const (E:=Momentum) (1:ℂ)) f

theorem actualCompConjugated_apply (f:SpaceTest) (x:Momentum):actualCompConjugated f x=conj (f x):=by
  change conj (f x)*(1:ℂ)=_
  exact mul_one _

theorem actualConjugated_support (f:SpaceTest):
    tsupport (actualCompConjugated f)=tsupport f:=by
  unfold tsupport
  have hs:Function.support (⇑(actualCompConjugated f):Momentum→ℂ)=Function.support (⇑f:Momentum→ℂ):=by
    ext x
    change (actualCompConjugated f x≠0)↔f x≠0
    simp [actualCompConjugated_apply]
  rw [hs]
theorem actualCompactSmear_back (i:ι) (f:SpaceTest)
    (hf:HasCompactSupport (⇑f:Momentum→ℂ)):
    (F.smear i f).back=(F.smear (F.conjugate i) (actualCompConjugated f)).act:=by
  have hg:HasCompactSupport (⇑(actualCompConjugated f):Momentum→ℂ):=by
    unfold HasCompactSupport
    rwa [actualConjugated_support]
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply R.dense.eq_zero_of_inner_right (𝕜:=ℂ)
  intro U
  rw [inner_sub_right,sub_eq_zero]
  change ⟪(U:H),((F.smear i f).back v:H)⟫_ℂ=⟪(U:H),((F.smear (F.conjugate i) (actualCompConjugated f)).act v:H)⟫_ℂ
  rw [←(F.smear i f).formal,←inner_conj_symm,F.sample i f hf,F.sample _ _ hg,←integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x=>?_)
  change conj (f x * (F.form i).read x v U)=actualCompConjugated f x * (F.form (F.conjugate i)).read x U v
  rw [map_mul,actualCompConjugated_apply,F.adjoint]
  rfl
#print axioms XuGap.actualCompConjugated_apply
#print axioms XuGap.actualConjugated_support
#print axioms XuGap.actualCompactSmear_back
end XuGap
