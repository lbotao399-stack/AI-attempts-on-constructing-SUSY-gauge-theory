import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! R111 finite algebra only. No Wilson Gibbs, Taylor limit, or H3 theorem is axiomatized. -/
namespace D06.DenseSource111

/-- Product-rule polynomial after commuting the distinct Haar directions and integrating
the f derivative by parts. The two mixed-score terms cancel. -/
theorem cross_IBP_integrand (p q py qx qxy u v : ℝ) :
    -(p*(qxy+qx*u+q*v)) + (py*qx+p*qxy+p*qx*u) =
    py*qx-p*q*v := by ring

/-- Remote scalar covariance once the three individual IBPs are applied.
Mixed log-weight Hessian is minus the mixed hopping-current derivative. -/
theorem neutral_covariance (bb ej fj mixed fixed : ℝ) :
    4*bb+2*(-ej)+2*(-fj)+(mixed-(-fixed)) =
    4*bb-2*(ej+fj)+mixed+fixed := by ring

theorem cross_force_square (v z : Fin 3 → Fin 3 → ℝ)
    (h : ∀ j k, v j k = z k j) :
    ∑ j, ∑ k, v j k * z k j = ∑ j, ∑ k, (v j k)^2 := by
  simp [← h, sq]

/-- Bounded error and a free block with norm ≤u pay the fourth moment with
the actual second moment of the error; no fourth-moment convergence assumed. -/
theorem propagated_fourth (u e M : ℝ) (hM : |e| ≤ M) :
    (u+e)^4 ≤ 8 * (u^4+M^2*e^2) := by
  have h2 : e^2 ≤ M^2 := by
    calc
      e^2 = |e|^2 := (sq_abs e).symm
      _ ≤ M^2 := pow_le_pow_left₀ (abs_nonneg _) hM 2
  have hs : (u+e)^2 ≤ 2*(u^2+e^2) := by nlinarith [sq_nonneg (u-e)]
  have hs2 := pow_le_pow_left₀ (sq_nonneg (u+e)) hs 2
  nlinarith [sq_nonneg (u^2-e^2), mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg e)]

theorem mixed_absorption (s t : ℝ) : 2*s*t ≤ s^2+t^2 := by nlinarith [sq_nonneg (s-t)]

theorem mesoscopic_budget (r : ℝ) (k : Nat) :
    (r^k)^2 * (r^k)^2 = r^(4*k) := by ring

#print axioms cross_IBP_integrand
#print axioms neutral_covariance
#print axioms cross_force_square
#print axioms propagated_fourth
#print axioms mixed_absorption
#print axioms mesoscopic_budget
end D06.DenseSource111
