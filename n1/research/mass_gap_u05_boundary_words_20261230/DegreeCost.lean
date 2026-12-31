import BoundaryWords.ContactCost

/-! Normal ordering on a degree-k field has a uniform weighted bound. Apply the factorial only to the individual microscopic field. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open TwistedVacuum PairedWords ThermalWords
variable {n k r : ℕ} {P Q : Obs n} {m : ℝ}

variable [NeZero n]

theorem order_degree (p : 0 < m) (b : m ≤ 1) (k : ℕ) (l : List (Slot n))
    (e : l.length ≤ k) :
    weighted m (orderWord l) ≤ (k.factorial:ℝ) * ((Real.sqrt m)⁻¹)^k := by
  have g := inverse_root p b
  induction k generalizing l with
  | zero =>
    have el : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [el,orderWord,weighted_one]
  | succ k ih =>
    let H := (k.factorial:ℝ) * ((Real.sqrt m)⁻¹)^k
    have h : 0 ≤ H := by unfold H; positivity
    cases l with
    | nil =>
      rw [orderWord,weighted_one]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos (k+1))
        (one_le_pow₀ g)
    | cons i l =>
      have a : l.length ≤ k := by simpa using e
      have u : weighted m (FreeAlgebra.ι ℂ i * orderWord l) ≤ (Real.sqrt m)⁻¹ * H := by
        apply (weighted_mul _ _ _).trans
        rw [weighted_letter]
        exact mul_le_mul_of_nonneg_left (ih l a) (by positivity)
      have t : ∀ j : Fin l.length, weighted m (orderWord (l.eraseIdx j)) ≤ H := fun j =>
        ih _ ((List.length_eraseIdx_le _ _).trans a)
      rw [orderWord]
      apply (weighted_sub _ _ _).trans
      apply (add_le_add u (contraction_sum i l t)).trans
      have q : (l.length:ℝ) ≤ (k:ℝ) * (Real.sqrt m)⁻¹ :=
        (show (l.length:ℝ) ≤ (k:ℝ) by exact_mod_cast a).trans
          (le_mul_of_one_le_right (by positivity) g)
      apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right q h)).trans
      unfold H
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      exact le_of_eq (by ring)

theorem order_cost (p : 0 < m) (b : m ≤ 1) (e : P ∈ upTo n k) :
    weighted m (order P) ≤ ((k.factorial:ℝ) * ((Real.sqrt m)⁻¹)^k) * totalCoeffs P := by
  conv_lhs => rw [coeff_expansion P,map_sum]
  apply (weighted_sum _ _ _).trans
  rw [totalCoeffs,Finset.mul_sum]
  refine Finset.sum_le_sum fun l g => ?_
  rw [map_smul,weighted_scale,order_mon,mul_comm _ ‖coeffs P l‖]
  exact mul_le_mul_of_nonneg_left (order_degree p b k _ (in_degree e g)) (norm_nonneg _)

omit [NeZero n] in
theorem total_is_weight (P : Obs n) : totalCoeffs P = weighted 1 P := by
  simp [totalCoeffs,weighted]

#print axioms BoundaryWords.order_degree
#print axioms BoundaryWords.order_cost
#print axioms BoundaryWords.total_is_weight

end BoundaryWords
end
