import XuGap.SlotTable
import XuGap.TensorReadout

/-!
# Termwise tensor covariance on the finite input slots alone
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
variable {G : SphereFlows PlanePair} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : AngleModes ρ G E)
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (p₀ : ProbeWard P P₀ L) (hu : spinRay u 0 = 1)
variable {A} {m : ℕ} {W : PointRotation (F.rightHook.q (spinUnit 1))}
variable (U₀ : TensorReadout P W m) (O : SlotTable E V m) (a₀ : ModePolynomial A)
    (axes : G.coordinate)

structure SlotAction (U₀ : TensorReadout P W m) (O : SlotTable E V m)
    (a₀ : ModePolynomial A) : Prop where
  parity : ∀ j p i k, P.sign (O.op j p (slotUnit i) (slotUnit k)) =
    O.op j p (U₀.sign (slotUnit i)) (U₀.sign (slotUnit k))
  group : ∀ g j p i k, R.act g (O.op j p (slotUnit i) (slotUnit k)) =
    O.op j (modeLift (a₀.pull (Z.action.positionEntry g)) p)
      (U₀.rep g (slotUnit i)) (U₀.rep g (slotUnit k))
  left : ∀ j i k, W.act (O.op j (1,0) (slotUnit i) (slotUnit k)) =
    O.op j (1,0) (U₀.left (slotUnit i)) (slotUnit k) +
    O.op j (1,0) (slotUnit i) (U₀.left (slotUnit k))

variable {U₀ O a₀}

theorem SlotAction.extend (b₁ : SlotAction U₀ O a₀) :
    WilsonAction P W (a₀.orbitLift axes.turn B) (O.extend U₀.read) where
  grade j p v w := by
    rw [O.extend_apply,O.extend_apply,U₀.parity,U₀.parity]
    exact slotPairs_transform _ _ _ _ (b₁.parity j p) _ _
  rotate g j p v w := by
    rw [O.extend_apply,O.extend_apply,U₀.group,U₀.group,a₀.orbitLift_read]
    exact slotPairs_transform _ _ _ _ (b₁.group g j p) _ _
  cartan j v w := by
    rw [O.extend_apply,O.extend_apply,O.extend_apply,U₀.cartan,U₀.cartan]
    exact slotPairs_derive _ _ _ (b₁.left j) _ _

#print axioms XuGap.SlotAction.extend

end XuGap
