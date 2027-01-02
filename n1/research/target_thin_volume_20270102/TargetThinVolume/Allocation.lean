import Mathlib

/-! The exponent in (18) with the empty subset assigned unit weight. Allocate the full-cell exponent to individual labels before forming any torus partition. -/

namespace TargetThinVolume
noncomputable section
open Finset
open scoped BigOperators
variable {k : ℕ} {w M ρ : ℝ} {s t : Finset (Fin k)}
def charge (d : Finset (Fin k) → ℝ) (s : Finset (Fin k)) : ℝ :=
  if s = ∅ then 0 else d s + 1 - (2 * (s.card : ℝ) - 1) / 100 - 1 / 200

def weight (d : Finset (Fin k) → ℝ) (ρ M : ℝ) (s : Finset (Fin k)) : ℝ :=
  ρ ^ s.card * M ^ charge d s

def allocation (d : Finset (Fin k) → ℝ) (a : Fin k → ℝ) : Prop :=
  ∀ s, ∑ i ∈ s, a i ≤ charge d s

theorem atomic {d : Finset (Fin k) → ℝ} {a : Fin k → ℝ}
    (h : allocation d a) (r : 0 ≤ ρ) (m : 1 ≤ M) (s : Finset (Fin k)) :
    ∏ i ∈ s, (ρ * M ^ a i) ≤ weight d ρ M s := by
  rw [prod_mul_distrib,prod_const,← Real.rpow_sum_of_pos (zero_lt_one.trans_le m)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le m (h s)) (pow_nonneg r _)

end
end TargetThinVolume

#print axioms TargetThinVolume.charge
#print axioms TargetThinVolume.weight
#print axioms TargetThinVolume.allocation
#print axioms TargetThinVolume.atomic
