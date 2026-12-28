import XuGap.NullReading

/-!
# The vector and both odd fields under the same Lorentz transformation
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

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)

omit [MeasurableSpace Λ] in
theorem PointMultiplet.axial_read (F : PointMultiplet Z.fields.susy V τ) (x : WeylPair) :
    directionRead (spinRay x) (fun k => F.J k.1 k.2) = F.axialState (x,conj x) := by
  rw [directionRead_ray,F.axial_slots_read]
  rfl

theorem SpinMultiplet.axial_ray (g : Λ) (u : WeylPair) :
    A.act g (F.axialState (u,conj u)) =
      F.axialState (B.matrix g u,conj (B.matrix g u)) := by
  rw [A.axial]
  simp only [SpinKinematics.row,dottedMap,LinearMap.coe_mk,AddHom.coe_mk,
    starRingEnd_self_apply]

theorem SpinMultiplet.axial_vector (g : Λ) (w : Momentum) :
    A.act g (directionRead w (fun k => F.J k.1 k.2)) =
      directionRead (Z.action.position g w) (fun k => F.J k.1 k.2) := by
  refine spinRay_extend (P := fun w =>
    A.act g (directionRead w (fun k => F.J k.1 k.2)) =
      directionRead (Z.action.position g w) (fun k => F.J k.1 k.2))
    ?_ ?_ ?_ ?_ w
  · simp [directionRead]
  · intro w x hw hx
    rw [directionRead_add,map_add,map_add,directionRead_add,hw,hx]
  · intro r x hx
    rw [directionRead_real,map_smul,map_smul,directionRead_real,hx]
  intro u
  rw [B.position_ray,F.axial_read,F.axial_read,A.axial_ray]

omit [MeasurableSpace Λ] in
theorem PointMultiplet.oneForm_axial (F : PointMultiplet Z.fields.susy V τ)
    (w : Momentum) (y : WeylPair) :
    F.oneForm w y = (-1/(2*F.cX)) • F.rightHook.q y
      (directionRead w (fun k => F.J k.1 k.2)) := by
  simp only [oneForm,spinColumn,LinearMap.coe_mk,AddHom.coe_mk,HookFrame.q,
    rightHook,spinEval,LinearMap.smul_apply,LinearMap.add_apply,directionRead]
  module

theorem SpinMultiplet.velocity (g : Λ) (w : Momentum) (u : WeylPair) :
    A.act g (F.oneForm w (conj u)) =
      F.oneForm (Z.action.position g w) (conj (B.matrix g u)) := by
  rw [F.oneForm_axial,F.oneForm_axial,map_smul,A.right,A.axial_vector]
  simp only [dottedMap,LinearMap.coe_mk,AddHom.coe_mk,starRingEnd_self_apply]

theorem SpinMultiplet.current (g : Λ) (u : WeylPair) :
    A.act g (F.rayCurrent u) = F.rayCurrent (B.matrix g u) := by
  rw [F.current_axial,F.current_axial,map_smul,A.right,A.axial_ray]
  simp only [dottedMap,LinearMap.coe_mk,AddHom.coe_mk,starRingEnd_self_apply]

omit [MeasurableSpace Λ] in
theorem PointMultiplet.current_scale (F : PointMultiplet Z.fields.susy V τ)
    (r : ℝ) (u : WeylPair) : F.rayCurrent ((r:ℂ) • u) = (r:ℂ)^3 • F.rayCurrent u := by
  rw [rayCurrent,rayCurrent,onRay_scale,smul_comm]

#print axioms XuGap.PointMultiplet.axial_read
#print axioms XuGap.SpinMultiplet.axial_ray
#print axioms XuGap.SpinMultiplet.axial_vector
#print axioms XuGap.PointMultiplet.oneForm_axial
#print axioms XuGap.SpinMultiplet.velocity
#print axioms XuGap.SpinMultiplet.current
#print axioms XuGap.PointMultiplet.current_scale

end XuGap
