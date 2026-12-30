import TwistedVacuum.Products

/-! One boundary vector supplies both a creation channel and a removal channel. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def component (b : Bool) (z : ℂ) := if b then z else conj z

def emit (p : Bool) (v : Q → ℂ) : Carrier Q := ∑ i, component p (v i) • act p i

theorem component_star (p : Bool) (z : ℂ) : star (component p z) = component (!p) z := by
  cases p <;> simp [component]

theorem emit_star (p : Bool) (v : Q → ℂ) : (emit p v)ᴴ = emit (!p) v := by
  simp only [emit,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,component_star,act_star]

theorem emit_square (p : Bool) (v : Q → ℂ) (X : Carrier Q) :
    both (emit p v) (emit p v) X =
      ∑ i, ∑ j, (component p (v i) * component (!p) (v j)) •
        (act p i * X * act (!p) j) := by
  rw [both_apply,emit_star]
  unfold emit
  rw [Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm (component (!p) _)]

theorem emit_create (v : Q → ℂ) (X : Carrier Q) :
    both (emit true v) (emit true v) X =
      ∑ i, ∑ j, (v i * conj (v j)) • (act true i * X * act false j) := by
  rw [emit_square]
  rfl

theorem emit_remove (v : Q → ℂ) (X : Carrier Q) :
    both (emit false v) (emit false v) X =
      ∑ i, ∑ j, (v i * conj (v j)) • (act false j * X * act true i) := by
  rw [emit_square,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm]
    rfl

#print axioms TwistedVacuum.component
#print axioms TwistedVacuum.emit
#print axioms TwistedVacuum.component_star
#print axioms TwistedVacuum.emit_star
#print axioms TwistedVacuum.emit_square
#print axioms TwistedVacuum.emit_create
#print axioms TwistedVacuum.emit_remove

end TwistedVacuum
end
