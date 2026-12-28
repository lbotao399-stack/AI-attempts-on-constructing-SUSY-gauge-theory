import XuGap.PointMotion
import XuGap.WeylCircles

/-!
# One scalar and one exceptional component supply the moving-site laws
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable {s B : V} {u z : WeylPair} (h : PointScalar F s)

theorem PointMultiplet.unit_speed (F : PointMultiplet Z.fields.susy V τ)
    (x : Spatial) (v : V) :
    F.speed physicalUnit x v = F.motionD (spaceVector x) v := by
  rw [F.motion_read]
  change F.vector ((1:ℝ)⁻¹ • spaceVector x) v = _
  rw [inv_one,one_smul]
  rfl

include h in
theorem PointScalar.moving (x : Spatial)
    (d : (conj u) 0 * z 1 - (conj u) 1 * z 0 = 1)
    (a : SpecialCurl F (conj u) z B) :
    MovingSite F x u z s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u))
      (F.movingPrimitive (spaceVector x) u z B) := by
  refine ⟨h.even,F.current_odd _,F.oneForm_odd _ _,a.primitive_even _,
    h.polar_closed z,h.ray_first d,?_,?_⟩
  · rw [F.unit_speed]
    exact h.along d _
  · rw [F.unit_speed]
    exact h.ray_curl d a _

include h in
theorem PointScalar.paired (x : Spatial) (hu : spinRay u 0 = 1)
    (a : SpecialCurl F (conj u) (spinPartner (conj u)) B) :
    spinRay (conj (spinPartner (conj u))) 0 = 1 ∧
    MovingSite F x u (spinPartner (conj u)) s (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u))
      (F.movingPrimitive (spaceVector x) u (spinPartner (conj u)) B) := by
  have k := spinRay_conj_one u hu
  exact ⟨spinRay_conj_one _ (spinPartner_unit k),h.moving x (spinPartner_det k) a⟩

#print axioms XuGap.PointMultiplet.unit_speed
#print axioms XuGap.PointScalar.moving
#print axioms XuGap.PointScalar.paired

end XuGap
