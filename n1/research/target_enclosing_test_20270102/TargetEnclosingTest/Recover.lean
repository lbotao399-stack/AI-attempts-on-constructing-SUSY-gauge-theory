import TargetEnclosingTest.Frame

/-! Quantitative recovery of a separation vector from the four Euclidean time readings in any four different frames. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
def condition (t : I4 → ℝ) (i : I4) : ℝ :=
  ∑ j : I4, |(Matrix.vandermonde t)⁻¹ i j| * ‖poleVector (t j)‖

theorem recover_four (x : E4) (t : I4 → ℝ) (h : Function.Injective t)
    {ε : ℝ} (l : ∀ i, |turn (t i) x 0| ≤ ε) (i : I4) :
    |x i| ≤ condition t i * ε := by
  have v : IsUnit (Matrix.vandermonde t).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr h)
  have m : ((Matrix.vandermonde t)⁻¹).mulVec ((Matrix.vandermonde t).mulVec x) = x.ofLp := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ v, Matrix.one_mulVec]
  conv_lhs => rw [← m]
  rw [Matrix.mulVec,dotProduct,condition,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [time_row t x j,abs_mul,abs_mul,abs_norm,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (l j) (by positivity)

theorem norm_four (x : E4) {b : ℝ} (l : ∀ i, |x i| ≤ b) : ‖x‖ ≤ 2*b := by
  have h := (abs_nonneg _).trans (l 0)
  have m : (∑ i, ‖x i‖ ^ 2) ≤ ∑ _ : I4, b^2 := Finset.sum_le_sum
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs];exact l i) _)
  rw [← EuclideanSpace.norm_sq_eq,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at m
  norm_num at m
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith)

def parameter {k : ℕ} (i : Fin k) : ℝ := i.val

theorem parameter_injective (k : ℕ) : Function.Injective (@parameter k) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective (R := ℝ) h)

theorem threshold (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : I4 → Fin k), Function.Injective t →
      ∀ x : E4, x ≠ 0 → ∃ i, δ*‖x‖ ≤ |turn (parameter (t i)) x 0| := by
  obtain ⟨b,h⟩ := Finite.bddAbove_range (fun z : (I4 → Fin k) × I4 =>
    condition (parameter ∘ z.1) z.2)
  let K := max b 1
  have p : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  refine ⟨1/(4*K),by positivity,?_⟩
  intro t f x a
  by_contra! e
  have l := norm_four x (b := K*(1/(4*K)*‖x‖)) (fun i =>
    (recover_four x _ ((parameter_injective k).comp f) (fun j => (e j).le) i).trans
      (mul_le_mul_of_nonneg_right ((h (Set.mem_range_self (t,i))).trans (le_max_left b 1))
        (by positivity)))
  have m : 2*(K*(1/(4*K)*‖x‖)) = ‖x‖/2 := by field_simp; norm_num
  exact (norm_pos_iff.mpr a).not_ge (by linarith)

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.condition
#print axioms TargetEnclosingTest.recover_four
#print axioms TargetEnclosingTest.norm_four
#print axioms TargetEnclosingTest.parameter
#print axioms TargetEnclosingTest.parameter_injective
#print axioms TargetEnclosingTest.threshold
