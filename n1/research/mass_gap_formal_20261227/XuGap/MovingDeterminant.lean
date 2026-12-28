import XuGap.MixedAction
import XuGap.PolarCurlRead

/-!
# Opposite spin columns carry reciprocal scale factors

This cancellation keeps the contribution of the exceptional curl
at weight two. The mixed term gets an extra half-unit.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable (R : PointLorentz C B)
variable {E : ℝ} (h : boostFactor E (1/2) • B.matrix g u = v)
  (k : dottedMap (B.matrix g) (oppositeColumn u) = boostFactor E (1/2) • oppositeColumn v)

include h k in
theorem SpinKinematics.exceptional_factor (t : WeylPair) :
    dottedDet (conj (B.matrix g t)) (oppositeColumn v) * dottedDet v (B.matrix g t) =
      dottedDet (conj t) (oppositeColumn u) * dottedDet u t := by
  have e : boostFactor E (1/2) * dottedDet (conj (B.matrix g t)) (oppositeColumn v) =
      dottedDet (conj t) (oppositeColumn u) := by
    rw [← (dottedDet_scale _ _ _).2,← k,← dottedMap_conj,(B.proper g).dotted]
  have f : dottedDet v (B.matrix g t) = boostFactor E (1/2) * dottedDet u t := by
    rw [← h,(dottedDet_scale _ _ _).1,(B.proper g).determinant]
  rw [f,← mul_assoc,mul_comm _ (boostFactor _ _),e]

include h in
theorem SpinKinematics.mixed_factor (t : WeylPair) :
    dottedDet (conj v) (conj (B.matrix g t)) =
      boostFactor E (1/2) * dottedDet (conj u) (conj t) := by
  rw [scaled_column h,(dottedDet_scale _ _ _).1,← dottedMap_conj,(B.proper g).dotted]

include h k in
theorem PointLorentz.moving_ray (hb : f = boostFactor E 2 • R.act g b) (t : WeylPair) :
    F.velocityB v (oppositeColumn v) f (spinRay (B.matrix g t)) =
      boostFactor E 2 • R.act g (F.velocityB u (oppositeColumn u) b (spinRay t)) := by
  have m := SpinKinematics.exceptional_factor h k t
  have n := SpinKinematics.mixed_factor h t
  rw [F.primitive_symmetric_ray,F.primitive_symmetric_ray,smul_smul,m,n,hb,R.mixed h,map_add]
  simp only [map_smul]
  have r : boostFactor E 2 = boostFactor E (1/2)*boostFactor E (3/2) := by
    rw [← boostFactor_add,show (1:ℝ)/2 + 3/2 = 2 by norm_num]
  rw [r]
  module

include h k in
theorem PointLorentz.moving (hb : f = boostFactor E 2 • R.act g b) (w : Momentum) :
    F.velocityB v (oppositeColumn v) f (Z.action.position g w) =
      boostFactor E 2 • R.act g (F.velocityB u (oppositeColumn u) b w) := by
  exact cartRead_ext (fun x => F.columnB u (oppositeColumn u) b x.1 x.2)
    (fun x => F.columnB v (oppositeColumn v) f x.1 x.2) (R.act g)
    (boostFactor E 2) (Z.action.position g) (fun t => by
      rw [B.position]
      exact R.moving_ray h k hb t) w

#print axioms XuGap.SpinKinematics.exceptional_factor
#print axioms XuGap.SpinKinematics.mixed_factor
#print axioms XuGap.PointLorentz.moving_ray
#print axioms XuGap.PointLorentz.moving

end XuGap
