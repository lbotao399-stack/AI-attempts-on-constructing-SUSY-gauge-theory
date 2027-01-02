import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A determinant bound from the trace of the Gram matrix, with equality permitted in dimension zero. -/

namespace TargetThinPressure
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D R : Matrix ι ι ℂ}

theorem det_unit (A : Matrix ι ι ℂ)
    (h : (A * Aᴴ).trace.re ≤ Fintype.card ι) : ‖A.det‖ ≤ 1 := by
  have ps := posSemidef_self_mul_conjTranspose A
  let f := ps.isHermitian.eigenvalues
  have ht : (A * Aᴴ).trace.re = ∑ i, f i := by
    rw [ps.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re (f i)
  have hd : ‖A.det‖ ^ 2 = ∏ i, f i := by
    have key := ps.isHermitian.det_eq_prod_eigenvalues
    rw [det_mul, det_conjTranspose, ← RCLike.ofReal_prod] at key
    change A.det * (starRingEnd ℂ) A.det = ((∏ i, f i : ℝ) : ℂ) at key
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at key
    exact Complex.ofReal_injective key
  have hs : (∑ i, (f i - 1)) ≤ 0 := by
    rw [Finset.sum_sub_distrib,← ht]
    simpa using sub_nonpos.mpr h
  have e : ‖A.det‖ ^ 2 ≤ 1 := calc
    _ = ∏ i, f i := hd
    _ ≤ ∏ i, Real.exp (f i - 1) := by
      apply Finset.prod_le_prod (fun i _ => ps.eigenvalues_nonneg i)
      intro i _
      simpa only [sub_add_cancel] using Real.add_one_le_exp (f i - 1)
    _ = Real.exp (∑ i, (f i - 1)) := (Real.exp_sum _ _).symm
    _ ≤ 1 := Real.exp_le_one_iff.mpr hs
  nlinarith

end
end TargetThinPressure

#print axioms TargetThinPressure.det_unit
