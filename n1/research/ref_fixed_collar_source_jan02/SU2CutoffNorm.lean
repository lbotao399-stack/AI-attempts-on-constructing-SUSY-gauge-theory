import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases

open Matrix Complex
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

/-! Exact SU(2) chord identity in the physical operator-norm convention.
This standalone proof adapts the determinant-one matrix argument in
Paper.Step24.size_trace to a direct matrix theorem. -/
theorem su2_trace_opNorm_sq (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : Uᴴ * U = 1) (hd : U.det = 1) :
    ‖U-1‖^2 = 2 - U.trace.re := by
  have hA : star U = adjugate U := by
    have h2 : U*U.adjugate=1 := by rw [Matrix.mul_adjugate,hd,one_smul]
    calc star U=star U*(U*U.adjugate) := by rw [h2,mul_one]
      _ = _ := by rw [←mul_assoc,show star U*U=1 from hU,one_mul]
  have hprod : star (U-1)*(U-1)=((2-U.trace.re:ℝ):ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hsum : star U+U=U.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hA]; ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two,trace_fin_two,add_comm]
    have htr : U.trace=(U.trace.re:ℂ) := by
      refine Complex.ext (by simp) ?_
      have t : star U.trace=U.trace := by
        rw [←trace_conjTranspose]
        change trace (star U)=_
        rw [hA]
        simp [adjugate_fin_two,trace_fin_two,add_comm]
      simpa using Complex.conj_eq_iff_im.mp t
    calc _ = star U*U+1-(star U+U) := by rw [star_sub,star_one]; noncomm_ring
      _ = _ := by
        rw [show star U*U=1 from hU,hsum,htr]
        ext i j
        simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
        push_cast
        simp only [Complex.ofReal_re]
        ring
  have hpos : 0≤2-U.trace.re := by
    have hu : U ∈ unitaryGroup (Fin 2) ℂ := mem_unitaryGroup_iff'.mpr (show star U*U=1 from hU)
    have b : ∀ i, ‖U i i‖ ≤ 1 := fun i=>entry_norm_bound_of_unitary hu i i
    rw [trace_fin_two,add_re]
    linarith [(re_le_norm (U 0 0)).trans (b 0),(re_le_norm (U 1 1)).trans (b 1)]
  have n := Matrix.l2_opNorm_conjTranspose_mul_self (U-1)
  change ‖star (U-1)*(U-1)‖=‖U-1‖*‖U-1‖ at n
  rw [hprod,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_of_nonneg hpos] at n
  rw [sq,←n]

#print axioms su2_trace_opNorm_sq
