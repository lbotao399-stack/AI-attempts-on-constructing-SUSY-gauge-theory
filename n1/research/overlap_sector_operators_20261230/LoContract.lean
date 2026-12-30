import LoClaim
import VacuumChart

/-!
# Contraction by one diagonal matrix on both shear subgroups
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory VacuumBalance
namespace LorentzCorner
variable {T : Theory}

theorem contract {f : ℂ → ℝ} (hf : Continuous f) (hz : f 0 = 0)
    (h : ∀ z, f (4*z) = f z) (z : ℂ) : f z = 0 := by
  have small : ‖(1/4:ℂ)‖ < 1 := by norm_num
  have seq := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).mul_const z
  rw [zero_mul] at seq
  have lim := (hf.tendsto 0).comp seq
  rw [hz] at lim
  have eq : (fun n : ℕ => f ((1/4:ℂ)^n*z)) = fun _ => f z := by
    funext n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← h ((1/4:ℂ)^(n+1)*z),pow_succ]
      convert ih using 2
      ring
  change Tendsto (fun n : ℕ => f ((1/4:ℂ)^n*z)) atTop (𝓝 0) at lim
  rw [eq] at lim
  exact tendsto_nhds_unique tendsto_const_nhds lim

theorem upper_cont : Continuous upper := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem lower_cont : Continuous lower := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem upper_zero : upper 0 = 1 := by
  apply Subtype.ext
  change !![(1:ℂ),0;0,1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

theorem lower_zero : lower 0 = 1 := upper_zero

#print axioms LorentzCorner.contract
#print axioms LorentzCorner.upper_cont
#print axioms LorentzCorner.lower_cont
#print axioms LorentzCorner.upper_zero
#print axioms LorentzCorner.lower_zero
end LorentzCorner
