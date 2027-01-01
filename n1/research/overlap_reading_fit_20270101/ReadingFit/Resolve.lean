import ReadingFit.Removal

/-! The extended ratios agree with the finite alias expression at every point where the principal denominator is nonzero. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
namespace ReadingFit

variable (M j : ℕ) [NeZero M] (θ : ℝ)

theorem split_vector (p : Vector4) :
    aliasSum M j θ p = squareSum (uRest M j θ p) (wave (scale M p))
      (factor M j θ p / low (scale M p)) := by
  funext μ
  rw [split_sum]
  unfold squareSum wave factor low aliasTerm
  ring

theorem denom_eq (p : Vector4) (u : low (scale M p) ≠ 0) :
    denom M j θ p = low (scale M p) * (1 + sq (aliasSum M j θ p)) := by
  rw [split_vector,sq_translate,
    show sq (wave (scale M p)) = low (scale M p) * high (scale M p) from (identity_W _).symm]
  unfold denom
  dsimp only
  field_simp
  ring

theorem numerator_eq (p : Vector4) (u : low (scale M p) ≠ 0) (μ : Fin 4) :
    numerator M j θ p μ = low (scale M p) * aliasSum M j θ p μ := by
  rw [split_vector]
  unfold numerator squareSum
  field_simp
  ring

def scalar (p : Vector4) := low (scale M p) / denom M j θ p
def vector (p : Vector4) (μ : Fin 4) := numerator M j θ p μ / denom M j θ p

theorem regularized (p : Vector4) (u : low (scale M p) ≠ 0) :
    scalar M j θ p = 1/(1 + sq (aliasSum M j θ p)) ∧
    ∀ μ, vector M j θ p μ = aliasSum M j θ p μ / (1 + sq (aliasSum M j θ p)) := by
  constructor
  · rw [scalar,denom_eq M j θ p u]
    simpa only [mul_one] using mul_div_mul_left (1:ℝ) (1+sq (aliasSum M j θ p)) u
  · intro μ
    rw [vector,denom_eq M j θ p u,numerator_eq M j θ p u,mul_div_mul_left _ _ u]

end ReadingFit

#print axioms ReadingFit.split_vector
#print axioms ReadingFit.denom_eq
#print axioms ReadingFit.numerator_eq
#print axioms ReadingFit.regularized
