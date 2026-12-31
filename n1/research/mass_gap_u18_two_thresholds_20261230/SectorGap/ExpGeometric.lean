import Mathlib.Analysis.SpecialFunctions.Log.Basic
import SectorGap.ExpCut

/-!
# A degree chosen from the zero-coupling data

A positive tilt of the exponential series bounds its entire discarded
tail. The loss in the presence of cancellations enters logarithmically.
-/

noncomputable section
namespace SectorGap.ExpCut

theorem tilted_term (s x : ℝ) (j : ℕ) :
    term (Real.exp s * x) j = Real.exp ((j : ℝ) * s) * term x j := by
  rw [term, term, mul_pow, Real.exp_nat_mul, mul_div_assoc]

theorem tail (m : ℕ) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    Real.exp x - part m x ≤ Real.exp (Real.exp s * x - m * s) := by
  let f (j : ℕ) := if j < m then term x j else 0
  have cut : HasSum f (part m x) := by
    have e : part m x = ∑ j ∈ Finset.range m, f j :=
      Finset.sum_congr rfl fun j hj => (if_pos (Finset.mem_range.mp hj)).symm
    rw [e]
    exact hasSum_sum_of_ne_finset_zero fun j hj => if_neg (mt Finset.mem_range.mpr hj)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  refine hasSum_le (fun j => ?_) (((mass x).sub cut).mul_left _) (mass (Real.exp s * x))
  rw [tilted_term]
  have h : 0 ≤ term x j := by unfold term; positivity
  by_cases hj : j < m
  · simp only [f, if_pos hj, sub_self, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le h
  · rw [show f j = 0 from if_neg hj,sub_zero]
    apply mul_le_mul_of_nonneg_right _ h
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_gt hj) hs.le)

/-- L is the length of the allowed interval for the exponent.
V is the variation of the signed density at beta zero. A is
the positive margin times the beta-zero vacuum. -/
def count (s L V A : ℝ) : ℕ :=
  ⌈(Real.exp s * L + Real.log (1 + 2 * V / A)) / s⌉₊

theorem budget {s L V A : ℝ} (hs : 0 < s) (hV : 0 ≤ V) (hA : 0 < A) :
    Real.exp (Real.exp s * L - count s L V A * s) * V ≤ A / 2 := by
  have p : 0 < 1 + 2 * V / A := by positivity
  have b : Real.exp s * L + Real.log (1 + 2 * V / A) ≤ count s L V A * s :=
    (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have e : Real.exp (Real.exp s * L - count s L V A * s) ≤ (1 + 2 * V / A)⁻¹ := by
    rw [← Real.exp_log p, ← Real.exp_neg, Real.exp_le_exp]
    linarith
  apply (mul_le_mul_of_nonneg_right e hV).trans
  rw [inv_mul_le_iff₀ p]
  field_simp
  nlinarith

theorem uniform_tail {L x s : ℝ} (m : ℕ) (hs : 0 < s) (hx : 0 ≤ x) (hL : x ≤ L) :
    |Real.exp x - part m x| ≤ Real.exp (Real.exp s * L - m * s) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (below _ hx))]
  exact (tail m hx hs).trans (Real.exp_le_exp.mpr
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hL (Real.exp_pos _).le) _))

end SectorGap.ExpCut

#print axioms SectorGap.ExpCut.tilted_term
#print axioms SectorGap.ExpCut.tail
#print axioms SectorGap.ExpCut.budget
#print axioms SectorGap.ExpCut.uniform_tail
