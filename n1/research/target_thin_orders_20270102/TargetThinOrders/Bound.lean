import TargetThinOrders.Estimates
import TargetThinOrders.Form
import TargetMassCoefficients.Radial

/-! A finite initial segment controls every common monomial minorant. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter
open scoped Topology
variable {c : ℕ → ℝ} {t A : ℝ} {k : ℕ}
def budget (k : ℕ) : ℝ := 2 ^ (k+1) + 2

theorem budget_ge (k : ℕ) : 1 ≤ budget k := by
  unfold budget
  linarith [show (0:ℝ) ≤ 2^(k+1) by positivity]

theorem Shape.dominate (h : Shape c) {n : ℕ} (hn : 0 < n)
    (b : ∀ x : ℝ, 0 < x → x ≤ 1 → A*x^k ≤ ∑ i ∈ range (k+n), c i*x^i) :
    A ≤ budget k * Head c k := by
  obtain ⟨t,a⟩ := h.balance (range k)
  rcases a.1.eq_or_lt with h0|hp
  · have v : ∀ i < k, c i = 0 := by
      intro i hi
      apply le_antisymm _ (h.nn i)
      simpa [← h0] using a.2.2.1 (by linarith) i (mem_range.mpr hi)
    exact (limit_head hn v b).trans ((le_add_of_nonneg_right (h.nn _)).trans
      (h.edge.trans (le_mul_of_one_le_left h.head_nn (budget_ge k))))
  apply le_of_mul_le_mul_right _ (pow_pos hp k)
  have r := b t hp a.2.1
  rw [sum_range_add] at r
  exact (r.trans (add_le_add (h.low a) (h.high a hp n))).trans_eq
    (by rw [← add_mul,budget,mul_assoc])

open Polynomial TargetMassCoefficients
open scoped ComplexOrder

theorem coeval (p : ℂ[X]) (h : ∀ j, 0 ≤ p.coeff j) (j : ℕ) :
    row p j = ‖p.coeff j‖ := by
  simpa only [row, Complex.ofReal_re] using congrArg Complex.re (real_norm (h j)).symm

theorem degree_free (p : ℂ[X]) (h : ∀ j, 0 ≤ p.coeff j) (s : Shape (row p))
    (b : ∀ x : ℝ, 0 < x → x ≤ 1 → A*x^k ≤ ‖p.eval (x : ℂ)‖) :
    A ≤ budget k * Head (row p) k := by
  apply s.dominate (n := p.natDegree + 1) (by omega)
  intro x hx hu
  refine (b x hx hu).trans ?_
  rw [total p h hx.le]
  simp_rw [coeval p h]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => by positivity)

end
end TargetThinOrders

#print axioms TargetThinOrders.budget
#print axioms TargetThinOrders.budget_ge
#print axioms TargetThinOrders.Shape.dominate
#print axioms TargetThinOrders.coeval
#print axioms TargetThinOrders.degree_free
