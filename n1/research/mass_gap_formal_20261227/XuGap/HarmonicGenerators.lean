import XuGap.TurnDerivative

/-!
# The adjoint frame transports both indices of the inverse angular Laplacian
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

theorem ModePolynomial.turn_forward (i : α) (f : E) :
    Y.pull (wickMatrix S) (A.D i f) =
      ∑ a, (D.adj a i:ℂ) • A.D a (Y.pull (wickMatrix S) f) := by
  apply A.val_ext
  intro ω
  obtain ⟨ω,rfl⟩ : ∃ y, sphereTurn S y = ω :=
    ⟨sphereTurn S.symm ω,sphereTurn_symm S.symm ω⟩
  rw [Y.turn_test]
  simp only [map_sum,map_smul,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  exact Y.forward_test D i f ω

theorem ModePolynomial.turn_reverse (a : α) (f : E) :
    (∑ i, (D.adj a i:ℂ) • Y.pull (wickMatrix S) (A.D i f)) =
      A.D a (Y.pull (wickMatrix S) f) := by
  classical
  simp only [Y.turn_forward D, Finset.smul_sum, smul_smul,← Complex.ofReal_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,← Complex.ofReal_sum,D.orthogonal]
  simp

include D in
def ModePolynomial.harmonic : HarmonicTurn A (Y.pull (wickMatrix S)) where
  rot := S
  move := Y.turn_move S
  test := Y.turn_test S
  adj a i := D.adj a i
  forward := Y.turn_forward D
  reverse := Y.turn_reverse D

theorem ModePolynomial.harmonic_vector : (Y.harmonic D).onVectors (wickMatrix S) :=
  fun i j ω => D.wick i j ω.val

#print axioms XuGap.ModePolynomial.turn_forward
#print axioms XuGap.ModePolynomial.turn_reverse
#print axioms XuGap.ModePolynomial.harmonic_vector

end XuGap
