import XuGap.ExtremalSpan

/-!
# Weights of the rotated extremal spin tensors

The two spinors (1,z) and (-conj z,1) are the orthogonal frame
before division by their common norm. The dotted action is the
complex conjugate action. The source dimensions are twice the
spins plus one.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

open scoped ComplexConjugate

def spinLine (z : ℂ) : Fin 2 → ℂ := ![1,z]

def spinOther (z : ℂ) : Fin 2 → ℂ := ![-conj z,1]

theorem spin_nonzero (z : ℂ) : 1+conj z*z ≠ 0 := by
  rw [← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_one,← Complex.ofReal_add]
  exact_mod_cast (show (1:ℝ)+Complex.normSq z ≠ 0 from
    (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg z)).ne')

end XuGap
