import NativeBound.Coordinates

/-! Bound the finite elimination at the starting scale from the size of its unsolved matrix. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

variable {ι : Type} [Fintype ι] {E : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  {A : Module.End ℂ (∀ i, E i)} {C : ℝ}

theorem sweep_bound (c : 0 ≤ C) (h : ∀ x, ‖A x‖ ≤ C * ‖x‖)
    (x : ∀ i, E i) (n : ℕ) :
    ‖sweep A n x‖ ≤ (2+C)^n * ‖x‖ := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    have l : 1 ≤ 2 + C := by linarith
    have k : ‖x‖ ≤ (2+C)^n * ‖x‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ l)
    rw [sweep_next,pow_succ]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ih ((norm_sub_le _ _).trans (add_le_add k
      ((h _).trans (mul_le_mul_of_nonneg_left ih c))))).trans ?_
    exact le_of_eq (by ring)

theorem solve_bound (c : 0 ≤ C) (h : ∀ x, ‖A x‖ ≤ C * ‖x‖) {d : ℕ}
    (w : ι → ℕ) (r : ∀ i, w i ≤ d) (x : ∀ i, E i) :
    ‖ReadingFit.solve w A x‖ ≤ (2+C)^(d+1) * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  refine (norm_le_pi_norm (sweep A (w i+1) x) i).trans ?_
  exact (sweep_bound c h x _).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith : 1 ≤ 2 + C) (Nat.succ_le_succ (r i))) (norm_nonneg _))

end NativeBound

#print axioms NativeBound.sweep_bound
#print axioms NativeBound.solve_bound
