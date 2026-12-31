import PatchGap.Weak
import PatchGap.Curl

/-! One visit to the word. The marked occurrence is compared with the same positive coordinate and with its original sign. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

variable {t : ℝ} {V : Config n} {p : List (Link n × Bool)}

theorem tangent_bound (V : Config n) (z : Coordinate n) (e : Link n × Bool) :
    ‖tangent V z e‖ ≤ basisCost * ‖value V e‖ := by
  have p := impulse_le z e.1
  unfold value tangent
  split
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))
  rw [norm_neg,mul_comm]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left p (norm_nonneg _))

theorem tangent_error (V : Config n) (z : Coordinate n) (e : Link n × Bool) :
    ‖tangent V z e - tangent 1 z e‖ ≤ basisCost * ‖value V e-1‖ := by
  have p := impulse_le z e.1
  rw [flat_step]
  unfold value tangent
  split
  · rw [show impulse z e.1 * fundamental (V e.1) - impulse z e.1 =
        impulse z e.1 * (fundamental (V e.1) - 1) by rw [mul_sub,mul_one]]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))
  rw [show -(star (fundamental (V e.1)) * impulse z e.1) - -impulse z e.1 =
        -((star (fundamental (V e.1)) - 1)*impulse z e.1) by rw [sub_mul,one_mul,neg_sub_neg,neg_sub],
    norm_neg,mul_comm]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left p (norm_nonneg _))

theorem visit (e : Link n × Bool) (z : Coordinate n)
    (h : ‖fundamental (V e.1)-1‖ ≤ t) (hs : flipCost*t ≤ 1) :
    Bound (value V e) (tangent V z e) (value 1 e) (tangent 1 z e)
      unitCost (unitCost*(flipCost*t)) := by
  have he := value_error e h
  have f : value (1 : Config n) e = 1 := by simp [value,fund_one]
  have ff := tangent_bound (1 : Config n) z e
  rw [f,norm_one,mul_one] at ff
  have b := tangent_bound V z e
  have d := tangent_error V z e
  have a : ‖value V e‖ ≤ 2 := by
    have k := norm_le_norm_sub_add (value V e) 1
    rw [norm_one] at k
    linarith
  rw [f]
  unfold unitCost
  refine ⟨?_,by rw [norm_one]; linarith [basis_nn],?_⟩
  · nlinarith [basis_nn]
  nlinarith [basis_nn,norm_nonneg (value V e - 1)]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.tangent_bound
#print axioms XuGap.PatchGap.tangent_error
#print axioms XuGap.PatchGap.visit
