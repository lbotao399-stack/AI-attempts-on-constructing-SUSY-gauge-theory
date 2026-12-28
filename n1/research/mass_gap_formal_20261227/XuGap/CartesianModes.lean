import XuGap.CartesianL2
import XuGap.AngularKernel

/-!
# A constructed L² model of all centered polynomials of any fixed degree
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

attribute [local instance] angularHilbert_finite
variable (d : ℕ)

def angularGenerator (i : PlanePair) : Module.End ℂ (AngularHilbert d) :=
  (angleIso d).toLinearMap.comp
    ((centeredDeriv euclideanFlows i uniformAngle d).comp (angleIso d).symm.toLinearMap)

theorem angularGenerator_read (i : PlanePair) (f : AngularHilbert d) :
    angularRead d (angularGenerator d i f) =
      (centeredDeriv euclideanFlows i uniformAngle d ((angleIso d).symm f)).val := by
  change ((angleIso d).symm (angleIso d _)).val = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem angularGenerator_slope (i : PlanePair) (f : AngularHilbert d) (t : ℝ) :
    HasDerivAt (fun u => reangle (euclideanFlows.rot i u) (angularRead d f))
      (reangle (euclideanFlows.rot i t) (angularRead d (angularGenerator d i f))) t := by
  rw [angularGenerator_read]
  exact centeredDeriv_slope euclideanFlows i uniformAngle ((angleIso d).symm f) t

def cartesianModes : AngleModes uniformAngle euclideanFlows (AngularHilbert d) where
  val := angularRead d
  eval := angleKernel (angularRead d)
  cont := angleKernel_continuous _
  dual := angleKernel_dual _
  inner := angularRead_inner d
  mean f := centeredAngles_mean _ (angularRead_centered d f)
  D := angularGenerator d
  slope := angularGenerator_slope d

theorem cartesianModes_range :
    LinearMap.range (cartesianModes d).val = centeredAngles uniformAngle d := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact angularRead_centered d f
  intro f hf
  refine ⟨angleIso d ⟨f,hf⟩,?_⟩
  change ((angleIso d).symm (angleIso d ⟨f,hf⟩)).val = _
  rw [LinearEquiv.symm_apply_apply]

#print axioms XuGap.angularGenerator_read
#print axioms XuGap.angularGenerator_slope
#print axioms XuGap.cartesianModes_range

end XuGap
