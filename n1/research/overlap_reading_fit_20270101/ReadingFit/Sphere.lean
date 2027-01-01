import ReadingFit.Ratio

/-! A polynomial identity at every momentum, including the principal pole. This gives the sphere constraint without first dividing by the singular low factor. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
namespace ReadingFit

theorem sq_affine (u d : Vector4) (D A : ℝ) :
    sq (fun μ => D * u μ + A * d μ) =
      D^2 * sq u + 2*A*D*pairing d u + A^2 * sq d := by
  unfold sq pairing
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by dsimp; ring

theorem sq_divide (u : Vector4) (D : ℝ) :
    sq (fun μ => u μ / D) = sq u / D^2 := by
  simp only [sq,div_pow,Finset.sum_div]

variable (M j : ℕ) [NeZero M] (θ : ℝ) (p : Vector4)

theorem resolvent_identity :
    low (scale M p)^2 + sq (numerator M j θ p) =
      low (scale M p) * denom M j θ p := by
  unfold numerator
  rw [sq_affine,show sq (wave (scale M p)) = low (scale M p) * high (scale M p)
    from (identity_W _).symm]
  unfold denom
  dsimp only
  ring

theorem sphere : scalar M j θ p ^ 2 + sq (vector M j θ p) = scalar M j θ p := by
  unfold scalar vector
  rw [div_pow,sq_divide,← add_div,resolvent_identity]
  by_cases h : denom M j θ p = 0
  · simp [h]
  · rw [pow_two,mul_div_mul_right _ _ h]

end ReadingFit

#print axioms ReadingFit.sq_affine
#print axioms ReadingFit.sq_divide
#print axioms ReadingFit.resolvent_identity
#print axioms ReadingFit.sphere
