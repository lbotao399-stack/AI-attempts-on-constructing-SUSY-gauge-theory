import SeaDisk.Extract

/-! A polynomial whose fourth power is even and whose zeros lie on the imaginary axis has nonnegative coefficients in the orientation at one. -/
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
open scoped ComplexOrder

theorem bright_axis (h : Mirrored P) (a : Axial P) (p : 0 ≤ P.eval 1) : Bright P := by
  suffices ∀ k : ℕ, P.natDegree ≤ k → Bright P from this _ le_rfl
  intro k
  induction k generalizing P with
  | zero =>
    intro d
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero d)
    rw [e,eval_C] at p
    rw [e]
    exact bright_C p
  | succ k ih =>
    intro d
    by_cases le : P.natDegree ≤ k
    · exact ih h a p le
    obtain ⟨R,x,t,b,v,g,m,Q,rfl⟩ := extract_axis h a (by omega)
    have r : R ≠ 0 := fun y => by simp [y] at v
    have q : Q ≠ 0 := fun y => by simp [y] at le
    rw [natDegree_mul r q] at d
    exact g.mul (ih (m.cancel r h) a.tail (eval_tail b t p) (by omega))

#print axioms SeaDisk.bright_axis

end SeaDisk
end
