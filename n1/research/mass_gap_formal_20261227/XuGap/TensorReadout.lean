import XuGap.PolynomialGap
import XuGap.SlotCovariance

/-!
# Read a finite tensor summand in the full local field space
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

structure TensorReadout (P : PointParity R) (W : PointRotation (F.rightHook.q (spinUnit 1)))
    (m : ℕ) where
  read : V →ₗ[ℂ] SlotSpace m
  sign : Module.End ℂ (SlotSpace m)
  rep : Λ → Module.End ℂ (SlotSpace m)
  left : Module.End ℂ (SlotSpace m)
  parity : ∀ v, read (P.sign v) = sign (read v)
  group : ∀ g v, read (R.act g v) = rep g (read v)
  cartan : ∀ v, read (W.act v) = left (read v)

variable (U₀ : TensorReadout P W m)

theorem TensorReadout.quotient (v : V) (h : U₀.read v = 0) (g : Λ) :
    U₀.read (P.sign v) = 0 ∧ U₀.read (R.act g v) = 0 ∧ U₀.read (W.act v) = 0 := by
  simp only [U₀.parity,U₀.group,U₀.cartan,h,map_zero,and_self]

#print axioms XuGap.TensorReadout.quotient

end XuGap
