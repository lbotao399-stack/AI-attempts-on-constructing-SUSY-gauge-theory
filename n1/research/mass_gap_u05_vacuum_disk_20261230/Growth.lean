import SeaDisk.Factors
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Zero exclusion is used only for a single univariate polynomial. The bound holds inside a smaller disk. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
variable {xs : Multiset ℂ} {s : ℝ}

def Free (P : ℂ[X]) (r : ℝ) : Prop := ∀ z : ℂ, ‖z‖ ≤ r → P.eval z ≠ 0

theorem Free.nonzero (h : Free P r) (p : 0 ≤ r) : P ≠ 0 := by
  intro e
  exact h 0 (by simpa) (by simp [e])

theorem Free.distance (h : Free P r) (p : 0 < r) : ∀ w ∈ P.roots, r ≤ ‖w‖ := by
  intro w e
  exact le_of_not_ge (fun a => h w a ((mem_roots (h.nonzero p.le)).mp e))

theorem Free.bound (h : Free P r) (p : 0 < r) (a : P.natDegree ≤ d) (z : ℂ) :
    ‖P.eval z‖ ≤ (1+‖z‖/r)^d * ‖P.eval 0‖ := by
  rw [factor_value P z,factor_value P 0,norm_mul,norm_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (root_bound (h.distance p) p z).trans
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by simp; positivity) ((card_roots' _).trans a)) (norm_nonneg _)

theorem Free.exponential (h : Free P r) (p : 0 < r) (a : P.natDegree ≤ d) (z : ℂ) :
    ‖P.eval z‖ ≤ Real.exp (d * (‖z‖/r)) * ‖P.eval 0‖ := by
  refine (h.bound p a z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((add_comm _ _).le.trans (Real.add_one_le_exp _)) _

#print axioms SeaDisk.Free
#print axioms SeaDisk.Free.nonzero
#print axioms SeaDisk.Free.distance
#print axioms SeaDisk.Free.bound
#print axioms SeaDisk.Free.exponential

end SeaDisk
end
