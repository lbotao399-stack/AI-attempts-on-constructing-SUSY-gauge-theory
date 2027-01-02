import TargetThinGroups.Budget

/-! The forward guard and the estimate on the nonlinear price use different parts of the same inductive bound. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
def expression (J p g h : ℝ) := J*h + p*(g+h)^2

theorem guard {p g h : ℝ}
    (u : 0 ≤ p) (hp : p * screen c y ≤ 1) (s : η ≤ 1/4)
    (e : p*g ≤ 1/4) (a : h ≤ η * screen c y) (b : 0 ≤ η) :
    p*(g+h) ≤ 1/2 := by
  have z : p*h ≤ η := by
    calc
      _ ≤ p * (η * screen c y) := mul_le_mul_of_nonneg_left a u
      _ = η * (p * screen c y) := by ring
      _ ≤ η := mul_le_of_le_one_right b hp
  linarith

theorem nonlin {J p g h : ℝ}
    (j : 0 ≤ J) (u : 0 ≤ p) (s : η ≤ 1) (d : 0 ≤ η)
    (a : 0 ≤ h) (m : h ≤ η) (t : g^2 ≤ η) :
    expression J p g h ≤ reserve J p * η := by
  have sq : (g+h)^2 ≤ 4*η := by
    have v : h*h ≤ h := mul_le_of_le_one_right a (m.trans s)
    nlinarith [sq_nonneg (g-h)]
  unfold expression reserve
  linarith [mul_le_mul_of_nonneg_left sq u,mul_le_mul_of_nonneg_left m j,
    mul_nonneg j d,mul_nonneg (mul_nonneg j u) d]

end
end TargetThinGroups

#print axioms TargetThinGroups.expression
#print axioms TargetThinGroups.guard
#print axioms TargetThinGroups.nonlin
