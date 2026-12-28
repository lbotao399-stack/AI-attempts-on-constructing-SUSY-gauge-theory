import XuGap.ModePolynomial
import XuGap.ModeSamples

/-!
# A single linear action evaluated on real rotations and physical boosts
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable {α : Type}
variable {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A : AngleModes ρ G E)
variable {A} (Y : ModePolynomial A)

variable (A) in
def AngleModes.samples := Classical.choice A.has_samples

def ModePolynomial.pull (M : CartMatrix) : Module.End ℂ E :=
  A.samples.decode.comp (LinearMap.pi fun i =>
    Y.value (inverseWick M (A.samples.point i).val))

theorem ModePolynomial.pull_entire {M : ℂ → CartMatrix}
    (h : ∀ j k, Differentiable ℂ (fun z => M z j k)) (f : E) :
    Differentiable ℂ (fun z => Y.pull (M z) f) := by
  apply A.samples.decode.toContinuousLinearMap.differentiable.comp
  apply differentiable_pi.mpr
  intro i
  exact Y.value_entire (inverseWick_entire h (A.samples.point i).val) f

theorem ModePolynomial.pull_real (S : Momentum ≃ₗᵢ[ℝ] Momentum) (f : E) (ω : UnitSphere₃) :
    A.val (Y.pull (wickMatrix S) f) ω = A.val f (sphereTurn S.symm ω) := by
  obtain ⟨g,hg⟩ := Y.stable S.symm f
  have h (i : Fin A.samples.n) :
      Y.value (inverseWick (wickMatrix S) (A.samples.point i).val) f =
      A.val g (A.samples.point i) := by
    rw [hg,show inverseWick (wickMatrix S) (A.samples.point i).val =
      (fun j => ((sphereTurn S.symm (A.samples.point i)).val j:ℂ)) from
      funext (inverseWick_real S _), Y.on_sphere]
  change A.val (A.samples.decode (fun i =>
    Y.value (inverseWick (wickMatrix S) (A.samples.point i).val) f)) ω = _
  rw [funext h,A.samples.exactValue,hg]

theorem ModePolynomial.turn_test (S : Momentum ≃ₗᵢ[ℝ] Momentum) (f : E) (ω : UnitSphere₃) :
    A.val (Y.pull (wickMatrix S) f) (sphereTurn S ω) = A.val f ω := by
  rw [Y.pull_real,sphereTurn_symm]

#print axioms XuGap.ModePolynomial.pull_entire
#print axioms XuGap.ModePolynomial.pull_real
#print axioms XuGap.ModePolynomial.turn_test

end XuGap
