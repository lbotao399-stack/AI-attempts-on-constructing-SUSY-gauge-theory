import Scale
open ExteriorScale

-- One-sided odd tags and both kinds of even pairs.
example : neutral 2 0 0 1 ∧ neutral 0 0 1 1 ∧ ¬ neutral 0 0 0 1 ∧
    ¬ neutral 2 0 0 0 := by unfold neutral; decide
example : radius5 3 2 3 2 = 629856 ∧ radius5 3 2 3 3 = 23328 := by decide
example : (3^8 : Nat)^5 = (3^5)^8 ∧ (3^1 : Nat)^5 < (3^1)^8 := by decide
example : (2*1 : Nat)^10 * 1024^5 = 1024^6 ∧ (2*1 : Nat)^10 * 1024^10 < 1024^12 :=
  by decide

-- The first transition uses both half-budgets with equality.
private def x : Nat → Nat | 0 => 8 | 1 => 4 | _ => 2
private def s : Nat → Nat | 0 => 0 | 1 => 4 | _ => 1

theorem trajectory :
    x 2 + total s 3 ≤ 8 ∧
    paid s 2 3 3 + x 2 * 2 * 3^2 ≤ 8 * 2 * 3^2 ∧
    (3-2) * paid s 2 3 3 + 8 * 2^4 ≤ 8 * 2 * 3^3 := by
  apply transfer x s (fun _ => 16) (fun _ => 8) (fun _ => 1) 8 2 2 3 (by decide) (by decide)
  intro j hj
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl <;> decide

example : total s 3 = 5 ∧ paid s 2 3 3 = 56 := by decide
example : paid (fun _ => 8) 2 3 3 + 8 * 2^4 = 8 * 2 * 3^3 := by decide
-- Dropping the nonlinear restriction permits immediate growth.
example : 16*9 ≤ 8*8 + 2*(8:Nat)^2 ∧ 8 < (9:Nat) := by decide

#print axioms trajectory
#print axioms ExteriorScale.scalarDegree
#print axioms ExteriorScale.neutral
#print axioms ExteriorScale.degree
#print axioms ExteriorScale.mixedOdd
#print axioms ExteriorScale.halfLinear
#print axioms ExteriorScale.radius5
#print axioms ExteriorScale.radiusFloor
#print axioms ExteriorScale.radiusStep
#print axioms ExteriorScale.fourthCost
#print axioms ExteriorScale.degreeCost
#print axioms ExteriorScale.step
#print axioms ExteriorScale.total
#print axioms ExteriorScale.budget
#print axioms ExteriorScale.paid
#print axioms ExteriorScale.geometric
#print axioms ExteriorScale.paidTotal
#print axioms ExteriorScale.triadic
#print axioms ExteriorScale.triadicExact
#print axioms ExteriorScale.chargedCost
#print axioms ExteriorScale.transfer
#print axioms ExteriorScale.separate
