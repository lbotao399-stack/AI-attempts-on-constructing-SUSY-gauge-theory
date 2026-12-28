import XuGap.PolynomialPullback

/-!
# The real action preserves the inner product and transports evaluation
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
variable (S : Momentum ≃ₗᵢ[ℝ] Momentum)

theorem ModePolynomial.turn_inverse (f : E) :
    Y.pull (wickMatrix S) (Y.pull (wickMatrix S.symm) f) = f := by
  apply A.val_ext
  intro ω
  rw [Y.pull_real,Y.pull_real,sphereTurn_symm]

theorem ModePolynomial.turn_inner (f g : E) :
    ⟪Y.pull (wickMatrix S) f,Y.pull (wickMatrix S) g⟫_ℂ = ⟪f,g⟫_ℂ := by
  rw [← A.inner,← A.inner]
  rw [← ρ.invariant S (fun ω => conj (A.val (Y.pull (wickMatrix S) f) ω) *
    A.val (Y.pull (wickMatrix S) g) ω)]
  simp_rw [Y.turn_test]

theorem ModePolynomial.turn_move (ω : UnitSphere₃) :
    Y.pull (wickMatrix S) (A.eval ω) = A.eval (sphereTurn S ω) := by
  apply ext_inner_right ℂ
  intro f
  have e := Y.turn_inverse S f
  let g := Y.pull (wickMatrix S.symm) f
  change Y.pull (wickMatrix S) g = f at e
  rw [← e,Y.turn_inner,A.dual,A.dual,Y.turn_test]

#print axioms XuGap.ModePolynomial.turn_inverse
#print axioms XuGap.ModePolynomial.turn_inner
#print axioms XuGap.ModePolynomial.turn_move

end XuGap
