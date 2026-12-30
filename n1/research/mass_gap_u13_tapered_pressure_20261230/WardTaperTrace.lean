import XuGap.WardTaperComparison

/-!
# A signed trace cost and a purely quadratic upper bound
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem expense_eq (Y H : Matrix I I ℂ) :
    expense Y H = 2*(Y*H).trace.re + energy (Y*H) + energy Y := by
  rw [expense,energy, Matrix.conjTranspose_add,Matrix.conjTranspose_one,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one]
  simp only [Matrix.trace_add,Matrix.trace_one,Matrix.trace_conjTranspose,
    Complex.add_re,Complex.star_def,Complex.conj_re,Complex.natCast_re]
  unfold energy
  ring

omit [DecidableEq I] in
theorem cross_trace (Y H : Matrix I I ℂ) :
    2*(Y*H).trace.re ≤ energy Y + energy H := by
  have he := energy_nn (Y-Hᴴ)
  rw [energy,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose,Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, ← Matrix.conjTranspose_mul] at he
  simp only [Matrix.trace_sub,Matrix.trace_conjTranspose,Complex.sub_re,
    Complex.star_def,Complex.conj_re] at he
  rw [← energy_adjoint H,energy,energy,Matrix.conjTranspose_conjTranspose]
  linarith only [he]

theorem quadratic (Y H : Matrix I I ℂ) (hh : energy (Y*H) ≤ energy Y) :
    expense Y H ≤ energy H + 3 * energy Y := by
  rw [expense_eq]
  linarith only [cross_trace Y H,hh]

#print axioms XuGap.WardTaper.expense_eq
#print axioms XuGap.WardTaper.cross_trace
#print axioms XuGap.WardTaper.quadratic

end XuGap.WardTaper
