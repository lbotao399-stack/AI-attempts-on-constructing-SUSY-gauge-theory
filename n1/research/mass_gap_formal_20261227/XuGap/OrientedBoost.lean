import XuGap.OrientedFields

/-!
# Constructing the aligned segment including its full physical curl

Use the same tensor table and rotation to define the two sets of
fields, the comparisons at every energy and the physical motion.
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
variable {R : PointLorentz C B}
variable (A : SpecialTensor R)
variable (T : CapLift Z.action) (src : ScalarSource C s l)
  (p₀ : ∀ i j, C.HasParity false (F.J i j)) (r : RestAxes B u)
  (hx : ⟪spaceVector x,spinRay u⟫_ℝ = 0)

def SpecialTensor.turn : SegmentTurn C x u s (F.rayCurrent u)
    (F.oneForm (spaceVector x) (conj u)) (A.primitive u x) where
  v := spinUnit 0
  frame := r.frame R
  y := r.site x
  positions := r.same_site R hx
  f := s
  A := F.rayCurrent (spinUnit 0)
  D := F.oneForm (spaceVector (r.site x)) (conj (spinUnit 0))
  B := A.primitive (spinUnit 0) (r.site x)
  lab := A.line T src p₀ u x
  axes := A.line T src p₀ (spinUnit 0) (r.site x)
  scalar := src.spin_zero _ _
  current := fun e => R.turn (R.ray (r.left e))
  velocity := r.velocity_component hx
  primitive := A.covariant r hx

def SpecialTensor.oriented : OrientedSite C B x s u where
  special := A.site u
  curl := A.curl r.lab
  tensor := A.spin R.aligned u
  turn := A.turn T src p₀ r hx
  aligned := r.left

theorem SpecialTensor.motion : MovingSite F x u (oppositeColumn u) s (F.rayCurrent u)
    (F.oneForm (spaceVector x) (conj u)) (A.oriented T src p₀ r hx).primitive :=
  (A.oriented T src p₀ r hx).motion src

#print axioms XuGap.SpecialTensor.motion

end XuGap
