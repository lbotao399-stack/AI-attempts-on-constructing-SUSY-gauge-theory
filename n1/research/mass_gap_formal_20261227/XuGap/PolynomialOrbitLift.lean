import XuGap.PolynomialPath

/-!
# Lift polynomial harmonics without assuming an analytic boost action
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
variable {R : PointLorentz C B} (r : RestAxes B u)

variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw} [Fintype α]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : AngleModes ρ G E} (Y : ModePolynomial A)
    (J₀ : ∀ S, SpeedTurn G S)

theorem ModePolynomial.path_cartesian : (Y.path r J₀).cartesian := by
  intro t j w
  rw [Y.realTurn_rot]
  exact r.orbit_apply t j w

def ModePolynomial.orbitLift (B : SpinKinematics Z.action) : OrbitalLift A B where
  T g := Y.pull (Z.action.positionEntry g)
  path r := Y.path r J₀
  cartesian r := Y.path_cartesian r J₀
  continueModes r t := congrArg Y.pull (r.orbit_boost t)
  continueVector r t := r.orbit_boost t

theorem ModePolynomial.orbitLift_read (g : Λ) :
    (Y.orbitLift J₀ B).T g = Y.pull (Z.action.positionEntry g) := rfl

#print axioms XuGap.ModePolynomial.path_cartesian
#print axioms XuGap.ModePolynomial.orbitLift_read

end XuGap
