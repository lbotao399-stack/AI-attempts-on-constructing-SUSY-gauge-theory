import XuGap.ActualFaithfulChart
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap
variable {H ι L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (Z:ContinuumSector S L ι)
  (K:ActualOperators8Labels Z.fields) (A:ActualFreeFZAnchors Z.fields)
  (L₀:ActualFreeLabelClosure Z.fields)
/-- The two actual original source labels, normalized identity and gluino bilinear. -/
structure ActualFreeScalarAnchors where
  scalar : ι→₀ ℂ
  one : ι→₀ ℂ
  scalar_odd_zero : ∀ f,actualFreePointSmear Z.fields f true scalar=0
  one_odd_zero : ∀ f,actualFreePointSmear Z.fields f true one=0
  scalar_read : ∀ f,actualFreePointSmear Z.fields f false scalar=(A.fz f).scalar
  one_read : ∀ f,actualFreePointSmear Z.fields f false one=(∫ x,f.val x) • 1
variable (B:ActualFreeScalarAnchors Z A)
def actualFaithfulScalar:ActualFaithfulFieldSpace Z.fields K A:=
  (actualFreeRawPointMultiplet Z.fields K A).null.mkQ B.scalar
def actualFaithfulOne:ActualFaithfulFieldSpace Z.fields K A:=
  (actualFreeRawPointMultiplet Z.fields K A).null.mkQ B.one
theorem actualFaithfulOne_real (f:OriginalRealCompactTest):
    (actualFaithfulPointMultiplet Z.fields K A).smear f false (actualFaithfulOne Z K A B)=
    (∫ x,f.val x) • 1 := B.one_read f
theorem actualFaithfulOne_odd (f:OriginalRealCompactTest):
    (actualFaithfulPointMultiplet Z.fields K A).smear f true (actualFaithfulOne Z K A B)=0 :=
  B.one_odd_zero f
theorem actualFaithfulScalar_real (f:OriginalRealCompactTest):
    (actualFaithfulPointMultiplet Z.fields K A).smear f false (actualFaithfulScalar Z K A B)=
      ((actualFaithfulPointMultiplet Z.fields K A).fz f).scalar := B.scalar_read f
theorem actualFaithfulScalar_odd (f:OriginalRealCompactTest):
    (actualFaithfulPointMultiplet Z.fields K A).smear f true (actualFaithfulScalar Z K A B)=0 :=
  B.scalar_odd_zero f
theorem actualFaithfulOne_compact (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)):
    (actualFaithfulChart Z K A L₀).readTest false f (actualFaithfulOne Z K A B) =
      (∫ x,f x) • 1 :=by
  change actualFreePointSmear Z.fields (actualChartTest f).1 false B.one+
    Complex.I • actualFreePointSmear Z.fields (actualChartTest f).2 false B.one=_
  rw [B.one_read,B.one_read,(actualChartTest_eq f hf).1,(actualChartTest_eq f hf).2,
    smul_smul,←add_smul,←integral_const_mul]
  have hr : Integrable (actualChartReal f : Momentum→ℂ) := (actualChartReal f).integrable
  have hi : Integrable (actualChartImag f : Momentum→ℂ) := (actualChartImag f).integrable
  have he:(∫ x:Momentum,actualChartReal f x)+(∫ x:Momentum,Complex.I*actualChartImag f x)=∫ x:Momentum,f x:=by
    calc
      _ = (∫ x:Momentum,actualChartReal f x+Complex.I*actualChartImag f x) :=
        (integral_add hr (hi.const_mul Complex.I)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        exact congrArg (fun g:SpaceTest=>g x) (actualChartRealImag_eq f)
  rw [he]
#print axioms XuGap.actualFaithfulOne_real
#print axioms XuGap.actualFaithfulOne_odd
#print axioms XuGap.actualFaithfulScalar_real
#print axioms XuGap.actualFaithfulScalar_odd
#print axioms XuGap.actualFaithfulOne_compact
end XuGap
