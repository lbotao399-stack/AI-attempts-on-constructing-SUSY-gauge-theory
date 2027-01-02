import MinorReading
import MinorGrade

/-! # Control massless insertions by the massive vacuum on the same links

The mass occurs only in the comparison determinant. In particular this
does not use an inverse of the massless propagator at a zero mode. -/
namespace Paper.Occupied
open Matrix YM.CF YM.CF.Fock
open scoped MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
variable (h : Regular U) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

include h hm hm1

theorem mass_word (l : List (Component N)) :
    (Real.sqrt m)^l.length * ‖amplitude cut U (word l)‖ ≤
      ‖gluinoIntegral cut U m 0‖ := by
  rcases amplitude_minor cut U h l with hz | ⟨s,hs,hsq⟩
  · rw [hz,mul_zero]
    exact norm_nonneg _
  have e := minor_grade_bound _ (overlap_gram_le cut U h) hm hm1 s
  rw [hs,← massive_gram cut U h m,massive_gram_det cut U h m] at e
  have h4 : (Real.sqrt m)^4 = m^2 := by
    rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt hm.le]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (norm_nonneg _)
  rw [mul_pow,← pow_mul,Nat.mul_comm l.length 4,pow_mul,h4]
  exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans e

theorem mass_pairs (l : List (Component N)) {r : ℕ} (hl : l.length = 2*r) :
    m^r * ‖amplitude cut U (word l)‖ ≤ ‖gluinoIntegral cut U m 0‖ := by
  have b := mass_word cut U h hm hm1 l
  rwa [hl,pow_mul,Real.sq_sqrt hm.le] at b

theorem mass_word_bound (l : List (Component N)) :
    ‖amplitude cut U (word l)‖ ≤ (Real.sqrt m)⁻¹ ^ l.length *
      ‖gluinoIntegral cut U m 0‖ := by
  rw [inv_pow,le_inv_mul_iff₀ (by positivity : 0 < (Real.sqrt m)^l.length)]
  exact mass_word cut U h hm hm1 l

end
end Paper.Occupied
