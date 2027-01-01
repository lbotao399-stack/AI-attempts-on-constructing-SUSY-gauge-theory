import ChargeLimit.APTone

/-! Nonconstant periodic gauge waves and their exact finite differences. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker

lemma mesh_le (n : 1 < N.val) : mesh N ≤ Real.pi := by
  rw [mesh,div_le_iff₀ (by exact_mod_cast N.pos : 0 < (N.val:ℝ)),mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast n : (2:ℝ) ≤ N.val) Real.pi_pos.le

lemma root_ne (n : 1 < N.val) : rootOf N ≠ 1 := by
  have hm := mesh_pos N
  intro he
  rw [rootOf,phaseOf,← Complex.exp_zero] at he
  have hh := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by simpa using (show -Real.pi < mesh N by linarith [Real.pi_pos]))
    (by simpa using mesh_le n)
    (by simpa using Real.pi_pos) (by simpa using Real.pi_pos.le) he
  simpa using (show mesh N ≠ 0 from hm.ne') (by simpa using congrArg Complex.im hh)

lemma power (x : ZMod N.val) :
    rootOf N ^ (x+1).val = rootOf N * rootOf N ^ x.val := by
  let a : ℤ := ((x+1).val:ℤ) - 1 - x.val
  have ha : (a : ZMod N.val) = 0 := by simp [a]
  have he : mesh N * (x+1).val = mesh N + mesh N * x.val + mesh N * (a:ℝ) := by
    simp only [a,Int.cast_sub,Int.cast_one,Int.cast_natCast]
    ring
  have eq (m : ℕ) : rootOf N ^ m = phaseOf (mesh N * m) := by
    rw [rootOf,phaseOf,phaseOf,← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [eq,eq,he,phase_add,integer N a ha,mul_one,phase_add,rootOf]

lemma tone_step (cut x : Lattice N) (i j : Fin 4) :
    tone cut i (x + unitStep j) = if j = i then rootOf N * tone cut i x else tone cut i x := by
  by_cases he : j = i
  · subst j
    simp only [tone,Pi.add_apply,unitStep,Pi.single_eq_same,if_true]
    rw [show x i + 1 - cut i - 1 = x i - cut i - 1 + 1 by abel,power]
  simp [tone,he,unitStep,Ne.symm he]

end ChargeLimit.Screening
