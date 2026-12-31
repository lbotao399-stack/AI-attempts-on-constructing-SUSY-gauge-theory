import ScalarCentering.Jet
import Mathlib.Algebra.Group.Fin.Basic

/-! The physical test distance is the maximum of the four coordinate distances. -/
namespace ScalarCentering

abbrev Axis := Fin 4
abbrev Point := Axis → ℝ
abbrev Grid (n : ℕ) := Axis → Fin n

noncomputable def step (i : Axis) (t : ℝ) : Point := Pi.single i t
noncomputable def site {n : ℕ} (a : ℝ) (k : Grid n) : Point := fun i => (k i : ℝ) * a

variable {E : Type*} [NormedAddCommGroup E] {a B : ℝ}

def Variation (a B : ℝ) (f : Point → E) : Prop :=
  ∀ x y, ‖f y - f x‖ ≤ B * min ‖y - x‖ a

theorem split_displacement (x y : Point) :
    x + ∑ i, step i (y i - x i) = y := by
  ext j
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [step]
  · intro i _ h
    exact Pi.single_eq_of_ne (Ne.symm h) _
  · simp

theorem four_axes (hB : 0 ≤ B) {f : Point → E}
    (h : ∀ x i t, ‖f (x + step i t) - f x‖ ≤ B * min |t| a) :
    Variation a (4 * B) f := by
  intro x y
  let P (s : Finset Axis) := x + ∑ i ∈ s, step i (y i - x i)
  have hpath (s : Finset Axis) :
      ‖f (P s) - f x‖ ≤ (s.card : ℝ) * (B * min ‖y - x‖ a) := by
    induction s using Finset.induction_on with
    | empty => simp [P]
    | @insert i s hi ih =>
      have he : P (insert i s) = P s + step i (y i - x i) := by
        simp only [P, Finset.sum_insert hi]
        abel
      have ht : |y i - x i| ≤ ‖y - x‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - x) i
      rw [he, Finset.card_insert_of_not_mem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm ((s.card : ℝ) * _)]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (f (P s)) _).trans
        (add_le_add ((h _ _ _).trans (mul_le_mul_of_nonneg_left (min_le_min_right _ ht) hB)) ih)
  have he : P Finset.univ = y := split_displacement x y
  simpa [he, Axis, mul_assoc] using hpath Finset.univ

end ScalarCentering

#print axioms ScalarCentering.split_displacement
#print axioms ScalarCentering.four_axes
