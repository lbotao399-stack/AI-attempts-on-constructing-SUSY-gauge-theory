import FrameRotations.Average
import WardLib.Sl2Weight

/-! An explicit irrational angle. Its eighth powers form an injective sequence on the unit circle. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

open Complex

def phase : ℂˣ := Units.mk0 (exp ((Real.sqrt 2 : ℂ) * (2 * Real.pi * I))) (exp_ne_zero _)

theorem phase_norm : ‖(phase : ℂ)‖ = 1 := by
  change ‖exp ((Real.sqrt 2 : ℂ) * (2 * Real.pi * I))‖ = 1
  rw [← mul_assoc]
  simpa using Complex.norm_exp_ofReal_mul_I (Real.sqrt 2 * (2 * Real.pi))

theorem phase_injective : Injective (fun i : ℕ => phase ^ (8*i)) := by
  intro i j h
  have a : exp (((8*i:ℕ) : ℂ) * ((Real.sqrt 2 : ℂ) * (2 * Real.pi * I))) =
      exp (((8*j:ℕ) : ℂ) * ((Real.sqrt 2 : ℂ) * (2 * Real.pi * I))) := by
    rw [exp_nat_mul,exp_nat_mul]
    simpa only [phase,Units.val_pow_eq_pow_val,Units.val_mk0] using
      congrArg (fun z : ℂˣ => (z : ℂ)) h
  obtain ⟨k,e⟩ := exp_eq_exp_iff_exists_int.mp a
  by_contra ne
  let m : ℤ := 8 * (i : ℤ) - 8 * (j : ℤ)
  have p : m ≠ 0 := by unfold m; omega
  apply (irrational_sqrt_two.intCast_mul p).ne_int k
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (show (2 * (Real.pi : ℂ) * I) ≠ 0 from by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  unfold m
  push_cast at e ⊢
  linear_combination e

theorem diagonal_unit (z : ℂˣ) (h : ‖(z : ℂ)‖ = 1) : (Sl2.dg z).1 ∈ unitary M2 := by
  change (Sl2.dg z).1 ∈ Matrix.unitaryGroup (Fin 2) ℂ
  have c (x : ℂ) (a : ‖x‖ = 1) : star x * x = 1 := by
    rw [Complex.star_def, Complex.conj_mul',a]; norm_num
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Sl2.dg,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply]
  · exact c _ h
  · simpa using c ((z : ℂ)⁻¹) (by simp [h])

end FrameRotations

#print axioms FrameRotations.phase_norm
#print axioms FrameRotations.phase_injective
#print axioms FrameRotations.diagonal_unit
