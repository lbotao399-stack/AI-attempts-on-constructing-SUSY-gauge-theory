import ChiralAlignment.Prefix

/-! Sharp supremum norm of the real two-channel transformation. Inverting the level-q prefix costs at most exp C from the existing drift inequality. -/

noncomputable section

open Filter Topology Set Function
open Complex ChargedWave
namespace ChiralAlignment

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem row (r : ℝ) (u v : V) : mixBy r u v =
    (((1+r)/2:ℝ):ℂ) • u + (((1-r)/2:ℝ):ℂ) • v := by
  unfold mixBy
  push_cast
  module

theorem row_abs (r : ℝ) :
    |(1+r)/2| + |(1-r)/2| = max 1 |r| := by
  rcases le_total 1 r with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ (1+r)/2),abs_of_nonpos (by linarith : (1-r)/2 ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ r),max_eq_right h]
    ring
  rcases le_total r (-1) with k | k
  · rw [abs_of_nonpos (by linarith : (1+r)/2 ≤ 0),abs_of_nonneg (by linarith : 0 ≤ (1-r)/2),
      abs_of_nonpos (by linarith : r ≤ 0),max_eq_right (by linarith : 1 ≤ -r)]
    ring
  rw [abs_of_nonneg (by linarith : 0 ≤ (1+r)/2),abs_of_nonneg (by linarith : 0 ≤ (1-r)/2),
    max_eq_left (abs_le.mpr ⟨k,h⟩)]
  ring

theorem bound_row (r : ℝ) {u v : V} {b : ℝ} (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ b) :
    ‖mixBy r u v‖ ≤ max 1 |r| * b := by
  rw [row]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    ← row_abs,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

theorem norm_turn (r : ℝ) (w : V × V) :
    ‖turn r w‖ ≤ max 1 |r| * ‖w‖ := by
  simp only [Prod.norm_def,turn]
  exact max_le (bound_row r (le_max_left _ _) (le_max_right _ _))
    (bound_row r (le_max_right _ _) (le_max_left _ _))

theorem turn_sub (r : ℝ) (v w : V × V) :
    turn r (v-w) = turn r v - turn r w := by
  ext <;> simp only [turn,mixBy,Prod.fst_sub,Prod.snd_sub] <;> module

end ChiralAlignment

#print axioms ChiralAlignment.row
#print axioms ChiralAlignment.row_abs
#print axioms ChiralAlignment.bound_row
#print axioms ChiralAlignment.norm_turn
#print axioms ChiralAlignment.turn_sub
