import XuGap.EuclideanRows

/-!
# The adapted plane rotations are automorphisms of the field space

The same complete copies are preserved by the two real frame changes
and by the diagonal action at the intermediate angle.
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
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}

theorem TensorBasis.angle_cancel (B₀ : TensorBasis V) (w : B₀.L.indices → ℂ)
    (z : ℂ) (v : V) : B₀.angle w (-z) (B₀.angle w z v) = v := by
  suffices (B₀.angle w (-z)).comp (B₀.angle w z) = LinearMap.id
    from LinearMap.congr_fun this v
  apply B₀.basis.ext
  intro i
  rw [LinearMap.comp_apply,B₀.angle_basis,map_smul,B₀.angle_basis,smul_smul,
    ← Complex.exp_add,mul_neg,neg_mul,add_neg_cancel,Complex.exp_zero,one_smul,
    LinearMap.id_apply]

theorem TensorBasis.central_angle (B₀ : TensorBasis V) (a : B₀.L.copy → ℂ)
    (w : B₀.L.indices → ℂ) (z : ℂ) (v : V) :
    B₀.central a (B₀.angle w z v) = B₀.angle w z (B₀.central a v) := by
  suffices (B₀.central a).comp (B₀.angle w z) = (B₀.angle w z).comp (B₀.central a)
    from LinearMap.congr_fun this v
  apply B₀.basis.ext
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply,B₀.angle_basis,map_smul,B₀.central_basis,
    map_smul,B₀.angle_basis,smul_comm]

variable {u : WeylPair} (r : RestAxes B u) (R B₀)

theorem RestAxes.field_axis (z : ℂ) (v : V) :
    r.fieldTurn R B₀ 1 z v =
      R.act r.rot⁻¹ (B₀.angle B₀.planeLevel z (R.act r.rot v)) := by
  simp only [fieldTurn,mul_one,LinearMap.comp_apply]

theorem RestAxes.field_cancel (z : ℂ) (v : V) :
    r.fieldTurn R B₀ 1 (-z) (r.fieldTurn R B₀ 1 z v) = v := by
  rw [r.field_axis,r.field_axis,R.undo,B₀.angle_cancel,R.cancel]

def RestAxes.fieldEquiv (z : ℂ) : V ≃ₗ[ℂ] V where
  toLinearMap := r.fieldTurn R B₀ 1 z
  invFun := r.fieldTurn R B₀ 1 (-z)
  left_inv := r.field_cancel R B₀ z
  right_inv v := by simpa only [neg_neg] using r.field_cancel R B₀ (-z) v

variable {R B₀} (D : TensorLaw P B₀)

include D in
theorem TensorLaw.central_field (a : B₀.L.copy → ℂ) (z : ℂ) (v : V) :
    B₀.central a (r.fieldTurn R B₀ 1 z v) = r.fieldTurn R B₀ 1 z (B₀.central a v) := by
  rw [r.field_axis,D.central_turn,B₀.central_angle,D.central_turn,r.field_axis]

#print axioms XuGap.TensorBasis.angle_cancel
#print axioms XuGap.TensorBasis.central_angle
#print axioms XuGap.RestAxes.field_axis
#print axioms XuGap.RestAxes.field_cancel
#print axioms XuGap.TensorLaw.central_field

end XuGap
