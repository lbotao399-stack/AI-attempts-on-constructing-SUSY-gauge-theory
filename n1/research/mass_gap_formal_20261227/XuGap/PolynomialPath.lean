import XuGap.HarmonicGenerators
import XuGap.RealOrbit

/-!
# Build an entire harmonic path for each returning boost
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

def ModePolynomial.realAction (S : Momentum ≃ₗᵢ[ℝ] Momentum)
    {M : CartMatrix} (h : M = wickMatrix S) : HarmonicTurn A (Y.pull M) :=
  h.symm ▸ Y.harmonic (J₀ S)

theorem ModePolynomial.realAction_rot (S : Momentum ≃ₗᵢ[ℝ] Momentum)
    {M : CartMatrix} (h : M = wickMatrix S) :
    (Y.realAction J₀ S h).rot = S := by subst M; rfl

theorem ModePolynomial.realAction_vector (S : Momentum ≃ₗᵢ[ℝ] Momentum)
    {M : CartMatrix} (h : M = wickMatrix S) :
    (Y.realAction J₀ S h).onVectors M := by
  subst M
  exact Y.harmonic_vector (J₀ S)

def ModePolynomial.path : HarmonicPath A where
  T z := Y.pull (r.orbit z)
  xyz := r.orbit
  modes := Y.pull_entire r.orbit_entire
  rows := r.orbit_entire
  realTurn t := Y.realAction J₀ _ (r.orbit_real t)
  vector t := Y.realAction_vector J₀ _ (r.orbit_real t)

theorem ModePolynomial.realTurn_rot (t : ℝ) :
    ((Y.path r J₀).realTurn t).rot = r.turn t :=
  Y.realAction_rot J₀ _ (r.orbit_real t)

#print axioms XuGap.ModePolynomial.realAction_rot
#print axioms XuGap.ModePolynomial.realAction_vector
#print axioms XuGap.ModePolynomial.realTurn_rot

end XuGap
