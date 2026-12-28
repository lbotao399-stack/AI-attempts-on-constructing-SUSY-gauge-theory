import XuGap.ModeSlope
import XuGap.SpeedTurn

/-!
# Transport rotation generators by differentiating only real polynomial tests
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
variable [Fintype α] {S : Momentum ≃ₗᵢ[ℝ] Momentum} (D : SpeedTurn G S)

omit [Fintype α] in
theorem ModePolynomial.turn_derivative (S : Momentum ≃ₗᵢ[ℝ] Momentum) (i : α)
    (f : E) (ω : UnitSphere₃) :
    fderiv ℝ (Y.extension (Y.pull (wickMatrix S) f)) (S ω.val) (S (G.speed i ω.val)) =
      A.val (A.D i f) ω := by
  let H := Y.extension (Y.pull (wickMatrix S) f)
  have hd : HasDerivAt (fun t => S (G.rot i t ω.val)) (S (G.speed i ω.val)) 0 :=
    S.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (G.deriv i ω.val)
  have h : Differentiable ℝ H := Y.extension_diff _
  have a := (h (S (G.rot i 0 ω.val))).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [G.start] at a
  have e : H ∘ (fun t => S (G.rot i t ω.val)) =
      fun t => A.val f (sphereTurn (G.rot i t) ω) :=
    funext fun t => (Y.extension_sphere _ (sphereTurn S (sphereTurn (G.rot i t) ω))).trans
      (Y.turn_test _ _ _)
  rw [e] at a
  exact a.unique (A.point_slope i f ω)

theorem ModePolynomial.forward_test (i : α) (f : E) (ω : UnitSphere₃) :
    A.val (A.D i f) ω =
      ∑ a, (D.adj a i:ℂ) * A.val (A.D a (Y.pull (wickMatrix S) f)) (sphereTurn S ω) := by
  rw [← Y.turn_derivative S,D.change,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul,← Y.derivative a _ (sphereTurn S ω),Complex.real_smul]
  rfl

#print axioms XuGap.ModePolynomial.turn_derivative
#print axioms XuGap.ModePolynomial.forward_test

end XuGap
