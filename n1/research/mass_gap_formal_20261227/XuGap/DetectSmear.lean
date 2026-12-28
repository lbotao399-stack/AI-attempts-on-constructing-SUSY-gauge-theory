import XuGap.DenseProbe
import XuGap.PhysicalSmear

/-!
# Recover the uncompressed compact smears from the origin form by translation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)

def MultipletChart.testSum (f : SpaceTest) (s : V) : Module.End ℂ J.resolution.smooth :=
  (Z.fields.smear (C.label false s) f).act + (Z.fields.smear (C.label true s) f).act

theorem MultipletChart.testSum_inner {f : SpaceTest} (hf : HasCompactSupport ⇑f)
    (s : V) (a b : J.resolution.smooth) :
    ⟪(a : H),(C.testSum f s b : H)⟫_ℂ =
      ∫ z, f z * C.point s (J.translate (-z) a) (J.translate (-z) b) := by
  simp only [testSum,LinearMap.add_apply,Submodule.coe_add,inner_add_right,
    Z.fields.sample _ f hf,point,Z.read_origin,mul_add]
  exact (integral_add (Z.sample_integrable _ f hf a b) (Z.sample_integrable _ f hf a b)).symm

theorem MultipletChart.testSum_eq {f : SpaceTest} (hf : HasCompactSupport ⇑f)
    {s v : V} (h : ∀ a b, C.point s a b = C.point v a b) :
    C.testSum f s = C.testSum f v := by
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  let a := C.testSum f s b - C.testSum f v b
  have eq : ⟪(a : H),(C.testSum f s b : H)⟫_ℂ = ⟪(a : H),(C.testSum f v b : H)⟫_ℂ := by
    rw [C.testSum_inner hf,C.testSum_inner hf]
    simp only [h]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right]
  exact sub_eq_zero.mpr eq

#print axioms XuGap.MultipletChart.testSum_inner
#print axioms XuGap.MultipletChart.testSum_eq

end XuGap
