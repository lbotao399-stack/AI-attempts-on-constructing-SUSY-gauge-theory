import XuGap.AlignedSpin
import XuGap.SegmentMatch

/-!
# An oriented site with a special primitive

The weight-two tensor is the input primitive of the special curl.
The primitive at the physical displacement is fixed by its formula,
before forming the radial expansion.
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


variable {C} {p : Bool} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}

variable {l b : V} {z : WeylPair}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
  {w : Momentum} {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H}

structure OrientedSite (C : MultipletChart Z F) (B : SpinKinematics Z.action)
    (x : Spatial) (s : V) (u : WeylPair) where
  special : V
  curl : F.Special (conj u) (oppositeColumn u) special
  tensor : special ∈ C.evenTypes 2
  turn : SegmentTurn C x u s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u))
    (F.velocityB u (oppositeColumn u) special (spaceVector x))
  aligned : turn.frame.spinAligned B

variable (o : OrientedSite C B x s u)

def OrientedSite.primitive : V := F.velocityB u (oppositeColumn u) o.special (spaceVector x)

theorem OrientedSite.low_type (h : C.axialVector) : o.primitive ∈ C.curlSpace :=
  h.velocityB o.tensor _ _ _

theorem OrientedSite.motion (a : ScalarSource C s l) :
    MovingSite F x u (oppositeColumn u) s (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) o.primitive :=
  a.motion o.curl (oppositeColumn_det o.turn.frame.lab) x o.turn.lab.primitive.1

structure OrientedSegment (C : MultipletChart Z F) (B : SpinKinematics Z.action)
    (s : V) (w : Momentum) where
  x : Spatial
  nonzero : x ≠ 0
  vector : spaceVector x = (1/2:ℝ) • w
  K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H
  data : ∀ u, spinRay u 0 = 1 → ⟪w,spinRay u⟫_ℝ = 0 →
    Nonempty (OrientedSite C B x s u) ∧
      Nonempty (PhysicalMatch C x s u (oppositeColumn u) K)

def OrientedSegments (C : MultipletChart Z F) (B : SpinKinematics Z.action) (s : V) :=
  ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → Nonempty (OrientedSegment C B s w)

#print axioms XuGap.OrientedSite.low_type
#print axioms XuGap.OrientedSite.motion

end XuGap
