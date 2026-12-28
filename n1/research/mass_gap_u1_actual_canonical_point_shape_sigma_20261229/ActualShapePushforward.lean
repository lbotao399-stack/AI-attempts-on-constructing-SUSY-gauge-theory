import XuGap.ContinuumSector
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import XuGap.TimeFrequency
noncomputable section
open MeasureTheory Measure Filter Topology Real Set
open scoped SchwartzMap ENNReal NNReal
namespace XuGap
variable (L:Momentum≃ₗ[ℝ]Momentum)
def actualShapeJacobian :ℝ≥0:=addHaarScalarFactor ((volume:Measure Momentum).map L) volume
theorem actualShapeJacobian_pos :0<actualShapeJacobian L:=by
  letI:IsAddHaarMeasure ((volume:Measure Momentum).map L):=L.toContinuousLinearEquiv.isAddHaarMeasure_map _
  exact addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
theorem actualShapeJacobian_map :(volume:Measure Momentum).map L=
    actualShapeJacobian L • (volume:Measure Momentum):=by
  letI:IsAddHaarMeasure ((volume:Measure Momentum).map L):=L.toContinuousLinearEquiv.isAddHaarMeasure_map _
  exact isAddLeftInvariant_eq_smul _ _
def actualShapePush (g:SpaceTest):SpaceTest:=
  ((actualShapeJacobian L:ℝ):ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.symm.toContinuousLinearEquiv g
theorem actualShapePush_apply (g:SpaceTest) (x:Momentum):
    actualShapePush L g x=((actualShapeJacobian L:ℝ):ℂ)*g (L.symm x):=rfl
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
omit [CompleteSpace V] in
theorem actualShapePush_integral (g:SpaceTest) (F:Momentum→V):
    (∫ y,actualShapePush L g y • F y)=∫ x,g x • F (L x):=by
  have h:=L.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.integral_map
    (μ:=volume) (fun y:Momentum=>g (L.symm y) • F y)
  change (∫ y,g (L.symm y) • F y ∂(volume:Measure Momentum).map L)=
    ∫ x,g (L.symm (L x)) • F (L x) at h
  simp only [LinearEquiv.symm_apply_apply] at h
  rw [actualShapeJacobian_map,integral_smul_nnreal_measure,NNReal.smul_def] at h
  simp_rw [actualShapePush_apply,mul_smul,Complex.coe_smul]
  rw [integral_smul]
  exact h
theorem actualShapePush_mass (g:SpaceTest):
    (∫ y,actualShapePush L g y)=∫ x,g x:=by
  simpa only [smul_eq_mul,mul_one] using (actualShapePush_integral L g (fun _:Momentum=>(1:ℂ)))
theorem actualShapePush_L1 (g:SpaceTest):
    (∫ y,‖actualShapePush L g y‖)=∫ x,‖g x‖:=by
  have h:=L.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.integral_map
    (μ:=volume) (fun y:Momentum=>‖g (L.symm y)‖)
  change (∫ y,‖g (L.symm y)‖ ∂(volume:Measure Momentum).map L)=
    ∫ x,‖g (L.symm (L x))‖ at h
  simp only [LinearEquiv.symm_apply_apply] at h
  rw [actualShapeJacobian_map,integral_smul_nnreal_measure,NNReal.smul_def] at h
  simp only [actualShapePush_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (NNReal.zero_le_coe : 0≤(actualShapeJacobian L:ℝ))]
  rw [integral_const_mul]
  simpa only [smul_eq_mul] using h
theorem actualShapePush_support (g:SpaceTest) {e:ℝ}
    (h:∀ x,g x≠0→‖x‖≤e) (y:Momentum) (hy:actualShapePush L g y≠0):
    ‖y‖≤‖L.toContinuousLinearEquiv.toContinuousLinearMap‖*e:=by
  have hz:g (L.symm y)≠0:=by
    intro hz
    apply hy
    simp [actualShapePush_apply,hz]
  have hY:y=L (L.symm y):=(L.apply_symm_apply y).symm
  rw [hY]
  exact (L.toContinuousLinearEquiv.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h _ hz) (norm_nonneg _))
#print axioms XuGap.actualShapeJacobian_pos
#print axioms XuGap.actualShapeJacobian_map
#print axioms XuGap.actualShapePush_apply
#print axioms XuGap.actualShapePush_integral
#print axioms XuGap.actualShapePush_mass
#print axioms XuGap.actualShapePush_L1
#print axioms XuGap.actualShapePush_support
end XuGap
