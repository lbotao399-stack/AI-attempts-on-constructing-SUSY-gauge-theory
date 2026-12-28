import ChainDiagonal

/-!
# Comparison with the exact centered Weyl entries
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {ι : Type} [Fintype ι] {L : ℕ} [NeZero L]

variable (p : Orbit ι L)

theorem put_eval (f : ι → ℂ) (i : ι) : (asSite.symm f : Line ι) i = f i := rfl

def sineError (v : Line ι) : Line ι :=
  asSite.symm fun i => ((clipped (angle (p.level i))-Real.sin (angle (p.level i)):ℝ):ℂ) * v i

theorem sine_error (v : Line ι) : ‖sineError p v‖ ≤ 32*‖secondY p v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [secondY_entry,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖((clipped (angle (p.level i))-Real.sin (angle (p.level i)):ℝ):ℂ) * v i‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (clip_control _) (norm_nonneg _)

def differenceError (v : Line ι) : Line ι := (1/2:ℂ) • secondX p v + sineError p v

theorem difference_bound (v : Line ι) :
    ‖differenceError p v‖ ≤ 1/2*‖secondX p v‖ + 32*‖secondY p v‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ (sine_error p v))
  rw [norm_smul]
  norm_num

def falling (v : Line ι) : Line ι :=
  asSite.symm fun i => (v (p.forward i)-v (p.forward.symm i))/2 + (Real.sin (angle (p.level i)):ℂ)*v i

def rising (v : Line ι) : Line ι :=
  asSite.symm fun i => (v (p.forward.symm i)-v (p.forward i))/2 + (Real.sin (angle (p.level i)):ℂ)*v i

omit [NeZero L] in
theorem fall_identity (v : Line ι) :
    shiftFront p.forward (rates p) v = falling p v + differenceError p v := by
  apply PiLp.ext
  intro i
  rw [front_eval,differenceError,PiLp.add_apply,PiLp.add_apply,PiLp.smul_apply]
  simp only [rates,ratio,secondX,falling,sineError,put_eval,
    smul_eq_mul, Complex.ofReal_sub,Complex.ofReal_one]
  ring

omit [NeZero L] in
theorem rise_identity (v : Line ι) :
    shiftBack p.forward (rates p) v = rising p v + differenceError p v := by
  apply PiLp.ext
  intro i
  rw [back_eval,differenceError,PiLp.add_apply,PiLp.add_apply,PiLp.smul_apply]
  simp only [rates,ratio,secondX,rising,sineError,put_eval,
    smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem falling_bound (h : speed L ≤ 1/16) (v : Line ι) :
    Real.sqrt (speed L) * ‖v - keep p v‖ ≤
      ‖falling p v‖ + 1/2*‖secondX p v‖ + 33*‖secondY p v‖ := by
  have a := front_residual p h v
  rw [fall_identity] at a
  linarith only [a.trans (norm_add_le _ _),difference_bound p v,norm_nonneg (secondY p v)]

theorem rising_bound (h : speed L ≤ 1/16) (he : Even L) (v : Line ι) :
    Real.sqrt (speed L) * ‖v‖ ≤
      ‖rising p v‖ + 1/2*‖secondX p v‖ + 33*‖secondY p v‖ := by
  have a := wrong_side p h he v
  rw [rise_identity] at a
  linarith only [a,norm_add_le (rising p v) (differenceError p v),difference_bound p v]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.put_eval
#print axioms XuGap.MagneticGrid.sine_error
#print axioms XuGap.MagneticGrid.difference_bound
#print axioms XuGap.MagneticGrid.fall_identity
#print axioms XuGap.MagneticGrid.rise_identity
#print axioms XuGap.MagneticGrid.falling_bound
#print axioms XuGap.MagneticGrid.rising_bound
