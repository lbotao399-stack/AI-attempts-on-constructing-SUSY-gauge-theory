import XuGap.PointEvaluation
import XuGap.CollisionDescent

/-!
# Point boosts in the same physical frame as the radial integral

The action is given on the point tensor space, without any choice
of primitive or weight. Evaluate it on smooth vectors first.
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


variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}

variable {q : Module.End ℂ V} {B : PointBoost q}

structure PointAxes (C : MultipletChart Z F) (T : SpinFrame Z u v) (B : PointBoost q) where
  rotate : Module.End ℂ V
  even : ∀ s, B.parity s = s → C.HasParity false s
  rotated : ∀ s, B.parity s = s → C.HasParity false (rotate s)
  covariance : ∀ E : GapScale, ∀ s, C.contravariant (T.boost E).g
    (B.act (Real.log (1/(E:ℝ))) s) (rotate s)

variable (A : PointAxes C T B)

theorem PointAxes.component (h : B.Weight j s) : T.component C j s (A.rotate s) := by
  intro E i l
  rw [← A.covariance E s i l,h,C.point_scale]
  rfl

include A in
theorem PointAxes.combine (hs : B.parity s = s ∧ B.Weight 2 s)
    (ha : B.parity a = a ∧ B.Weight 2 a) :
    C.HasParity false (s+a) ∧
      ∃ f, C.HasParity false f ∧ T.component C 2 (s+a) f := by
  have h : B.parity (s+a) = s+a := by rw [map_add,hs.1,ha.1]
  refine ⟨A.even _ h,A.rotate (s+a),A.rotated _ h,A.component ?_⟩
  intro t
  rw [map_add,hs.2,ha.2,smul_add]

#print axioms XuGap.PointAxes.component
#print axioms XuGap.PointAxes.combine

end XuGap
