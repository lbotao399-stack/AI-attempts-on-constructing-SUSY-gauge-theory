import OrderedMass.Taylor

/-! Two sufficient tests for the same absolute differences. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Metric
variable {R A B : ℝ} {w : ℂ} {p q : ℂ → ℂ}
variable {χ : ℂ → ℂ} {C : ℝ}

def Budget (A : ℝ) (p : ℂ → ℂ) : Prop := TaylorBudget A p ∨ Coefficients A p

theorem Budget.bound (h : Budget A p) (hp : DiffContOnCl ℂ p (ball 0 2))
    (z : ℂ) (hz : z ∈ sphere (0:ℂ) 2) : ‖p z‖ ≤ A :=
  h.elim (fun ht => ht.bound hp z hz) (fun hs => hs.bound z hz)

theorem budget_payment (hχ : DiffContOnCl ℂ χ (ball 0 2))
    (hp : DiffContOnCl ℂ p (ball 0 2)) (hq : DiffContOnCl ℂ q (ball 0 2))
    (h₀ : χ 0 * q 0 = 1) (hc : ‖χ 0 * p 0‖ ≤ C)
    (ha : Budget A (change χ p)) (hb : Budget B (change χ q))
    (hB : B ≤ 1/2) : Payment 2 (A + C * B) χ p q :=
  simple_payment hχ hp hq h₀ hc (ha.bound (change_regular hχ hp))
    (hb.bound (change_regular hχ hq)) hB

#print axioms OrderedMass.Budget
#print axioms OrderedMass.Budget.bound
#print axioms OrderedMass.budget_payment

end OrderedMass
end
