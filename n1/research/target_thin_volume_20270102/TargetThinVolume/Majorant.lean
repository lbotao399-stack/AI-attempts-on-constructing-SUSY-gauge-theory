import TargetThinVolume.Term

/-! The sum of all marked products has a volume exponent controlled by the sum of the individual block prices. Compatibility can be dropped after the coefficient estimate. -/

namespace TargetThinVolume
noncomputable section
open Finset
open scoped BigOperators
variable {k : ℕ} {w M ρ : ℝ} {s t : Finset (Fin k)}
variable {C I : Type} [Fintype C] {m : ℕ} {r : ℝ} {d : Finset (Fin k) → ℝ}
  {G : I → C → Finset (Fin k)} {F : I → C → Finset (Fin m)}
  {A S : Finset I}
variable {α : I → ℝ} {z : Finset I → ℂ} {U b : ℝ}
omit [Fintype C] in
theorem subproducts {a : I → ℝ} (h : ∀ i ∈ A, 0 ≤ a i) :
    ∑ S ∈ A.powerset, ∏ i ∈ S, a i ≤ Real.exp (∑ i ∈ A, a i) := by
  rw [←prod_one_add,Real.exp_sum]
  exact prod_le_prod (fun i hi => add_nonneg zero_le_one (h i hi))
    (fun i _ => (add_comm _ _).trans_le (Real.add_one_le_exp _))

theorem majorant (h : ready d w) (p : 0 ≤ ρ) (b : 0 ≤ r) (e : 1 ≤ M)
    (a : ∀ i ∈ A, 0 ≤ α i) (u : 0 ≤ U)
    (l : ∀ S ∈ A.powerset, z S ≠ 0 → exactCover S G ∧ exactCover S F ∧
      ‖z S‖ ≤ U * ∏ i ∈ S, α i) :
    ‖∑ S ∈ A.powerset, z S‖ * base k m w ρ r M ^ Fintype.card C ≤
      U * Real.exp (∑ i ∈ A, α i * cost d ρ r M G F i) := by
  have x : 0 < M := zero_lt_one.trans_le e
  have y : 0 ≤ base k m w ρ r M := by unfold base; positivity
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg y _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (subproducts
    (fun i hi => mul_nonneg (a i hi) (positive_cost p b e i))) u)
  rw [Finset.sum_mul,Finset.mul_sum]
  refine sum_le_sum fun S hS => term h p b e ?_ u (l S hS)
  exact fun i hi => a i (mem_powerset.mp hS hi)

end
end TargetThinVolume

#print axioms TargetThinVolume.subproducts
#print axioms TargetThinVolume.majorant
