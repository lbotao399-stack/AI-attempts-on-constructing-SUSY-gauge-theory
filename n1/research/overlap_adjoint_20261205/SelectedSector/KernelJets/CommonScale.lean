import KernelJets.Defect

/-! A single polynomial in the two directional row budgets bounds every vector and base term needed by a raw occurrence. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {u : E} {D P L T : ℝ}
open ActualSixPhysicalRows851 ActualEnergyOccurrence851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    {U : E → Rows F B C K}
variable (r : Physical N u D P T U)

def speed (D : ℝ) := D+(D+D)
def capacity (P : ℝ) := 3*P^3

theorem speed_nn (hd : 0 ≤ D) : 0 ≤ speed D := by unfold speed; positivity

theorem cap_one (hp : 1 ≤ P) : 1 ≤ capacity P :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hp)

theorem cap_le (hp : 1 ≤ P) : P ≤ capacity P := by
  have a : P ≤ P^3 := by simpa using pow_le_pow_right₀ hp (show 1 ≤ 3 by decide)
  exact a.trans (le_mul_of_one_le_left (zero_le_one.trans (one_le_pow₀ hp)) (by norm_num))

theorem lift_cost {f : E → ℝ} {a b : ℝ} (h : priced N u a (b*T) f)
    (ha : 0 ≤ a) (le : a ≤ speed D) (ht : 1 ≤ T) (size : b ≤ capacity P) :
    priced N u (speed D) (capacity P*T) f :=
  relax h ha le ((norm_nonneg (f u)).trans (by simpa using h.2 0 (Nat.zero_le _)))
    (mul_le_mul_of_nonneg_right size (zero_le_one.trans ht))

omit [DecidableEq C] in
include r in
theorem first_cost {f : E → ℝ} (h : priced N u D (P*T) f) :
    priced N u (speed D) (capacity P*T) f :=
  lift_cost h r.rate (le_add_of_nonneg_right (add_nonneg r.rate r.rate)) r.position (cap_le r.size)

omit [DecidableEq C] in
include r in
theorem second_cost {f : E → ℝ} (h : priced N u (D+D) (P*(P*T)) f) :
    priced N u (speed D) (capacity P*T) f := by
  have a := r.rate
  rw [← mul_assoc,← sq] at h
  have t := pow_le_pow_right₀ r.size (show 2 ≤ 3 by decide)
  exact lift_cost h (by positivity) (le_add_of_nonneg_left a) r.position
    (t.trans (le_mul_of_one_le_left (zero_le_one.trans (one_le_pow₀ r.size)) (by norm_num)))

omit [DecidableEq C] in
include r in
theorem mixed_cost (i : CC C) :
    priced N u (speed D) (capacity P*T)
      (fun w => ((U w).Mᵀ *ᵥ eAll (U w)) i - (U w).coarse i) := by
  have h := mismatch_read r i
  rw [← mul_assoc,← sq,← add_mul] at h
  have a := r.rate
  refine lift_cost h (by positivity) (le_add_of_nonneg_left a) r.position ?_
  have v : P ≤ P^3 := by simpa using pow_le_pow_right₀ r.size (show 1 ≤ 3 by decide)
  have e := pow_le_pow_right₀ r.size (show 2 ≤ 3 by decide)
  unfold capacity
  linarith [r.size]

include r in
theorem defect_cost (i : CC C) :
    priced N u (speed D) (capacity P*T) (fun w => (defectMatrix (U w) *ᵥ carry (U w)) i) := by
  have h := defect_read r i
  rw [show P*T+P*(P*(P*T))+P*(P*(P*T)) = (P+2*P^3)*T by ring] at h
  refine lift_cost h (speed_nn r.rate) le_rfl r.position ?_
  have v : P ≤ P^3 := by simpa using pow_le_pow_right₀ r.size (show 1 ≤ 3 by decide)
  unfold capacity
  linarith

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.speed
#print axioms XuGap.KernelJets.capacity
#print axioms XuGap.KernelJets.speed_nn
#print axioms XuGap.KernelJets.cap_one
#print axioms XuGap.KernelJets.cap_le
#print axioms XuGap.KernelJets.lift_cost
#print axioms XuGap.KernelJets.first_cost
#print axioms XuGap.KernelJets.second_cost
#print axioms XuGap.KernelJets.mixed_cost
#print axioms XuGap.KernelJets.defect_cost
