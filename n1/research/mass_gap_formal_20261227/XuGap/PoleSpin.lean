import XuGap.PoleAction
import XuGap.PoleFrame
import XuGap.TensorOrbit

/-!
# Continuous finite orbit for every input field on the pole family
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
variable (D : TensorLaw P B₀)
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
attribute [local instance] poleAngles_compact

def PointLorentz.poleSpin (R : PointLorentz C B) (B₀ : TensorBasis V)
    (a : PoleAngles) : V ≃ₗ[ℂ] V :=
  (B.rest a.1.property).fieldEquiv R B₀ a.2.val

include D in
theorem TensorLaw.pole_finite (v : V) :
    FiniteOrbit fun a => (R.poleSpin B₀ a).symm v := by
  have o := D.orbit (g := B.orient) B.frame_continuous v
  have k : Continuous (fun a : PoleAngles => -(a.2.val:ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).neg
  have p := o.linear (fun a => B₀.angle B₀.planeLevel (-(a.2.val:ℂ)))
    (B₀.angle_orbit _ k)
  have f := p.linear (fun a => R.act (B.orient a)⁻¹)
    (D.orbit (g := fun a => (B.orient a)⁻¹) B.unframe_continuous)
  change FiniteOrbit fun a : PoleAngles =>
    (B.rest a.1.property).fieldTurn R B₀ 1 (-(a.2.val:ℂ)) v
  simp only [RestAxes.field_axis]
  exact f

include D in
theorem TensorLaw.pole_read (A : TensorWindow B₀ m) (a : PoleAngles) (v : V) :
    A.read (R.poleSpin B₀ a v) = A.compress (R.poleSpin B₀ a).toLinearMap (A.read v) :=
  A.descend _ (D.central_field (B.rest a.1.property) _ _) v

omit [MeasurableSpace Λ] [CompleteSpace H] in
theorem LorentzAction.time_one (X : LorentzAction J Λ) (v : Momentum) :
    X.onMomenta 1 v = v := by
  change jointVector (X.momentum 1 _) = _
  rw [X.unitMomentum,joint_split]

theorem EuclideanRows.pole {T : PolynomialRows V d m} (c : EuclideanRows P A T)
    (a : PoleAngles) : T.respects (B.poleTurn a) (R.poleSpin B₀ a).toLinearMap
      (A.compress (R.poleSpin B₀ a).toLinearMap) := by
  have e : ∀ v, Z.action.onMomenta 1 v 0 = v 0 := fun v => by rw [Z.action.time_one]
  have q := c.plane (B.rest a.1.property) 1 e a.2.val
  have k : (Z.action.axesOfTime 1 e).trans (B.poleTurn a) = B.poleTurn a := by
    ext v : 1
    change B.poleTurn a (Z.action.onMomenta 1 v) = _
    rw [Z.action.time_one]
  unfold SpinKinematics.poleTurn at k
  rw [k] at q
  exact q

#print axioms XuGap.TensorLaw.pole_finite
#print axioms XuGap.TensorLaw.pole_read
#print axioms XuGap.LorentzAction.time_one
#print axioms XuGap.EuclideanRows.pole

end XuGap
