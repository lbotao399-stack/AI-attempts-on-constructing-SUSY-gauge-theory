import XuGap.Sprint14Uniform
import XuGap.Sprint14Shift
import Mathlib.Tactic.LinearCombination

/-! The Eq labels have already been consumed on different fields.
Resolve the two remaining slots into centered derivatives and raw
output multiplications. The matrices below are in exterior order. -/
namespace XuGap.Sprint14

noncomputable section

theorem openOrder {A : Type*} [Ring A] (x y r s : A) (xs : x*s = -(s*x)) :
    (x+r)*(y+s) - x*y = r*y - s*x + r*s := by
  rw [add_mul, mul_add, mul_add, xs]
  noncomm_ring

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : I → I → V} {L : ℝ}

theorem scaleRows (h : Rows F L) (c : ℝ) :
    Rows (c • F) (|c| * L) := by
  intro u v hu hv
  have e : test (c • F) u v = c • test F u v := by
    simp only [test, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [smul_comm]
  rw [e, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h u v hu hv) (abs_nonneg _)

/-- A factor attached to a rescaled test must be paid back on the
original directions. This equivalence tracks the full inverse price. -/
theorem restoreRows {a γ : ℝ} (ha : 0 < a) :
    Rows ((a ^ γ) • F) L ↔ Rows F (a ^ (-γ) * L) := by
  have e : (a ^ (-γ)) * a ^ γ = 1 := by
    rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  constructor
  · intro h
    have b := scaleRows h (a ^ (-γ))
    rwa [smul_smul, e, one_smul, abs_of_pos (by positivity)] at b
  · intro h
    have b := scaleRows h (a ^ γ)
    rwa [abs_of_pos (by positivity), ← mul_assoc, mul_comm (a ^ γ), e, one_mul] at b

/-- Left raw, right raw and both raw. Each remaining raw slot contributes
one physical a, because the rest is an actual local output multiplication. -/
def extras (a : ℝ) (P Q D : I → I → V) :=
  a • (P - Q) + (a^2) • D

theorem extraRows {a η σ : ℝ} (ha : 0 < a) (P Q D : I → I → V)
    (hp : Rows P (L * a ^ (9/5 - η - σ)))
    (hq : Rows Q (L * a ^ (9/5 - η - σ)))
    (hd : Rows D (L * a ^ (4/5 - η - σ))) :
    Rows (extras a P Q D) (3*L * a ^ (14/5 - η - σ)) := by
  have b := rowsPlus (scaleRows (rowsMinus hp hq) a) (scaleRows hd (a^2))
  unfold extras
  convert b using 1
  have e1 : a ^ (14/5 - η - σ) = a * a ^ (9/5 - η - σ) := by
    rw [show 14/5 - η - σ = 1 + (9/5 - η - σ) by ring, Real.rpow_add ha, Real.rpow_one]
  have e2 : a ^ (14/5 - η - σ) = a^2 * a ^ (4/5 - η - σ) := by
    rw [show 14/5 - η - σ = ((2 : ℕ) : ℝ) + (4/5 - η - σ) by push_cast; ring,
      Real.rpow_add ha, Real.rpow_natCast]
  rw [abs_of_pos ha, abs_of_pos (by positivity : 0 < a^2)]
  linear_combination 2*L*e1 + L*e2

/-- Uniform bounds for the difference of the two ordered assignments.
All six inputs use LocalRead on ordinary rows and output multiplications.
This isolates the open-slot change before the separate raw half forms. -/
theorem extraRadii {n : ℕ} {a η σ : ℝ} (ha : 0 < a)
    (P Q D P' Q' D' : Site n → Site n → V)
    (hp : Rows P (L * a ^ (9/5 - η - σ)))
    (hq : Rows Q (L * a ^ (9/5 - η - σ)))
    (hd : Rows D (L * a ^ (4/5 - η - σ)))
    (hp' : Rows P' (L * a ^ (9/5 - η - σ)))
    (hq' : Rows Q' (L * a ^ (9/5 - η - σ)))
    (hd' : Rows D' (L * a ^ (4/5 - η - σ))) (R : ℕ) :
    let S := extras a P Q D - extras a P' Q' D'
    let cost := 6*L * a ^ (14/5 - η - σ)
    ‖full S‖ ≤ cost ∧ ‖inside S R‖ ≤ axisCost n ^ 4 * cost ∧
      ‖outside S R‖ ≤ (1 + axisCost n ^ 4) * cost := by
  have b := rowsMinus (extraRows ha P Q D hp hq hd) (extraRows ha P' Q' D' hp' hq' hd')
  rw [show 3*L * a ^ (14/5 - η - σ) + 3*L * a ^ (14/5 - η - σ) =
    6*L * a ^ (14/5 - η - σ) by ring] at b
  exact ⟨rowsFull b, allRadii b R⟩

end

end XuGap.Sprint14

#print axioms XuGap.Sprint14.openOrder
#print axioms XuGap.Sprint14.scaleRows
#print axioms XuGap.Sprint14.restoreRows
#print axioms XuGap.Sprint14.extraRows
#print axioms XuGap.Sprint14.extraRadii
