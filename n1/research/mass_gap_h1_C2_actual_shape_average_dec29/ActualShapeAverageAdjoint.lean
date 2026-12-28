import XuGap.ActualShapeAveragePointForm
import XuGap.ActualAdjointPointForm
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap ComplexConjugate
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (F:PointForm S.resolution.pieces)
 (g:SchwartzMap Momentum ℂ)
def actualShapeTestConj :SchwartzMap Momentum ℂ:=
  SchwartzMap.bilinLeftCLM ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)
    (Function.HasTemperateGrowth.const (E:=Momentum) (1:ℂ)) g
theorem actualShapeTestConj_apply (x:Momentum):actualShapeTestConj g x=conj (g x):=by
  change conj (g x)*(1:ℂ)=_
  exact mul_one _
theorem actualShapeAverage_adjoint (x:Momentum) (u v:S.resolution.smooth):
    (actualShapeAveragePointForm S (actualAdjointPointForm F) (actualShapeTestConj g)).read x u v=
      conj ((actualShapeAveragePointForm S F g).read x v u):=by
  change (∫ z:Momentum,actualShapeTestConj g z*(actualAdjointPointForm F).read (x+z) u v)=
    conj (∫ z:Momentum,g z*F.read (x+z) v u)
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_mul,actualShapeTestConj_apply,actualAdjointPointForm_matrix]
  rfl
#print axioms XuGap.actualShapeTestConj_apply
#print axioms XuGap.actualShapeAverage_adjoint
end XuGap
