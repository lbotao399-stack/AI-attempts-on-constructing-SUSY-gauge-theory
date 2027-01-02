import TreePaths.Count

/-! The actual probability Haar law is preserved by simultaneous left and right translations, separately at each non-tree edge. -/
namespace XuGap.TreePaths
noncomputable section
open scoped BigOperators

open MeasureTheory ActualFiniteSU2OverlapU01
open scoped ENNReal
variable {ι : Type} [Fintype ι] (a b : ι → SU2)

theorem right : Measure.IsMulRightInvariant gaugeHaar := by
  constructor
  intro g
  haveI : IsProbabilityMeasure (gaugeHaar.map (· * g)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  exact ActualSU2HaarU01.haar_unique _

theorem translate (g h : SU2) :
    MeasurePreserving (fun u => g * u * h⁻¹) gaugeHaar gaugeHaar := by
  haveI := right
  exact (measurePreserving_mul_right gaugeHaar h⁻¹).comp (measurePreserving_mul_left gaugeHaar g)

def haar (ι : Type) [Fintype ι] := Measure.pi fun _ : ι => gaugeHaar

theorem probability (ι : Type) [Fintype ι] : IsProbabilityMeasure (haar ι) := by
  unfold haar
  infer_instance

theorem rotate : MeasurePreserving
    (fun u : ι → SU2 => fun i => a i * u i * (b i)⁻¹) (haar ι) (haar ι) := by
  refine ⟨measurable_pi_lambda _ (fun i =>
    (translate (a i) (b i)).measurable.comp (measurable_pi_apply i)),?_⟩
  unfold haar
  rw [Measure.pi_map_pi (fun i => (translate (a i) (b i)).measurable.aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (translate (a i) (b i)).map_eq)

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.right
#print axioms XuGap.TreePaths.translate
#print axioms XuGap.TreePaths.haar
#print axioms XuGap.TreePaths.probability
#print axioms XuGap.TreePaths.rotate
