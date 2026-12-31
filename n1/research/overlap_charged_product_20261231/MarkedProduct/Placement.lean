import MarkedProduct.Expansion
import Mathlib.Data.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-! Two endpoint placements of one charged insertion. The two scalar evaluations can be complex. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

def first (v : ℕ → ℝ) (q : ℕ) : ℝ := ∏ j ∈ Finset.range q, v j

def last (v : ℕ → ℝ) (s N : ℕ) : ℝ := ∏ j ∈ Finset.Ico s N, v j

theorem join (v : ℕ → ℝ) {s N : ℕ} (r : s ≤ N) :
    first v s * last v s N = first v N :=
  Finset.prod_range_mul_prod_Ico v r

theorem from_zero (v : ℕ → ℝ) (N : ℕ) : last v 0 N = first v N := by
  simpa [first] using (join v (Nat.zero_le N))

theorem first_ne {v : ℕ → ℝ} {N : ℕ} (z : ∀ j < N, v j ≠ 0) :
    first v N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j hj => z j (Finset.mem_range.mp hj)

theorem exp_prefix {v : ℕ → ℝ} {q : ℕ} (z : ∀ j < q, v j ≠ 0) :
    Real.exp (chargeCost v q) = |first v q| := by
  rw [chargeCost,first,Real.exp_sum,Finset.abs_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [← Real.log_abs, Real.exp_log (abs_pos.mpr (z j (Finset.mem_range.mp hj)))]

structure Placement (v w : ℕ → ℝ) (s N : ℕ) : Prop where
  same : ∃ U H : ℂ, (last v s N : ℂ) * U = (last w s N : ℂ) * H ∧
    ‖U - 1‖ ≤ 1/4 ∧ ‖H - 1‖ ≤ 1/4

theorem cap {z : ℂ} (e : ‖z - 1‖ ≤ 1/4) :
    3/4 ≤ ‖z‖ ∧ ‖z‖ ≤ 5/4 := by
  have a := norm_sub_norm_le z 1
  have b := norm_sub_norm_le (1:ℂ) z
  rw [norm_sub_rev] at b
  rw [norm_one] at a b
  constructor <;> linarith

theorem ratio {v w : ℕ → ℝ} {s N : ℕ} (p : Placement v w s N) :
    3*|last w s N| ≤ 5*|last v s N| ∧ 3*|last v s N| ≤ 5*|last w s N| := by
  obtain ⟨U,H,t,x,y⟩ := p.same
  have h := congrArg norm t
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  obtain ⟨a,b⟩ := cap x
  obtain ⟨c,d⟩ := cap y
  have u := abs_nonneg (last v s N)
  have f := abs_nonneg (last w s N)
  constructor
  · linarith only [h,mul_le_mul_of_nonneg_left c f,mul_le_mul_of_nonneg_left b u]
  · linarith only [h,mul_le_mul_of_nonneg_left d f,mul_le_mul_of_nonneg_left a u]

end MarkedProduct

#print axioms MarkedProduct.join
#print axioms MarkedProduct.from_zero
#print axioms MarkedProduct.first_ne
#print axioms MarkedProduct.exp_prefix
#print axioms MarkedProduct.cap
#print axioms MarkedProduct.ratio
