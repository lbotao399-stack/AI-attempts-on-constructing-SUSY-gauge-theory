import XuGap.AngularTranslation
import XuGap.OrientedBoost

/-!
# The two-site displacement for every angular component

This is the ordered odd product identity before summing the
infinitesimal rotations. It also holds for the time component.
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

variable {C} {u z : WeylPair} {s l v w a b : V} {t : ℝ}
    {I : Type} {P₀ : Separated I V} {L : I → ℝ → SpherePair V}
attribute [local instance] sphere_compact
variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : AngleModes ρ G E)
variable [Fintype α]
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (p₀ : ProbeWard P P₀ L) (hu : spinRay u 0 = 1)

def SpecialTensor.velocity (Y : SpecialTensor R) (u : WeylPair) (w : Momentum) :=
  F.velocityB u (oppositeColumn u) (Y.site u) w

include src hu in
theorem SpecialTensor.pair_motion (P : PointParity R) (D : PairValue V) (y : Momentum) :
    pairDrift D (F.vectorEnd y) (F.rayCurrent u) s +
    pairDrift D (F.vectorEnd y) s (F.rayCurrent u) =
    (pairCenter D (F.nullD u) (F.oneForm y (conj u)) s -
      pairCenter D (F.nullD u) s (F.oneForm y (conj u))) +
    ((pairCharge D P.sign (F.rightHook.q (oppositeColumn u)) (Y.velocity u y) s -
      pairCharge D P.sign (F.rightHook.q (oppositeColumn u)) s (Y.velocity u y)) +
     (pairCharge D P.sign (F.rightHook.q (oppositeColumn u)) (F.oneForm y (conj u))
        (F.rayCurrent u) +
      pairCharge D P.sign (F.rightHook.q (oppositeColumn u)) (F.rayCurrent u)
        (F.oneForm y (conj u)))) := by
  have h := oppositeColumn_det hu
  apply pair_displacement _ _ _ _ _ (P.project_label src.scalar.1) (P.current _) (P.oneForm _ _)
    (src.ray_closed _)
  · rw [F.null_translation,src.first_ray h]
  · rw [F.vectorEnd_apply,src.first_velocity h]
  rw [F.vectorEnd_apply,F.null_translation]
  exact src.velocity_curl h (Y.curl hu) y

variable {q g : Module.End ℂ V}

omit [MeasurableSpace Λ] in
theorem ProbeTransfer.modes (a₀ : ProbeTransfer P₀ L q g) (k : I) :
    ∀ᶠ t in atTop, ∀ f i j v w, A.entry f i j L (a₀.move k) t v w =
      pairCharge (A.entry f i j L k t) g q v w := by
  filter_upwards [a₀.pair k] with t ht
  intro f i j v w
  simp only [AngleModes.entry,SphereLaw.pair_apply,ht,map_add,pairCharge]

#print axioms XuGap.SpecialTensor.pair_motion
#print axioms XuGap.ProbeTransfer.modes

end XuGap
