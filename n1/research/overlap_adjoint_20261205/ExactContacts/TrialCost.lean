import ExactContacts.ChartPlane

/-!
# At most twice the link degree exceptional values in each quaternion coordinate
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open Polynomial

def price (d J : ℕ) (R : ℝ) : ℝ :=
  2 * (2*d+1:ℕ) * (7:ℝ)^d * (3*J*R)^(2*d)

theorem price_one (d : ℕ) (b : 0 < J) (p : 1 ≤ R) : 1 ≤ price d J R := by
  have r : (1:ℝ) ≤ J := by exact_mod_cast b
  unfold price
  repeat' first | apply one_le_mul_of_one_le_of_one_le | apply one_le_pow₀
  all_goals first | assumption | norm_num

variable {f : ℝ → ℂ} {D : ℝ → ℝ} {x : ℝ}

theorem trial_few (p : 1 ≤ R) (j : Fin 4) (h : |x| ≤ 1) (w : 1 ≤ D x)
    (v : ∀ i : Fin J, 0 ≤ D (trial R j i) ∧ D (trial R j i) ≤ 7)
    (u : Section D d f) :
    (Finset.univ.filter fun i : Fin J => price d J R * ‖f (trial R j i)‖ < ‖f x‖).card ≤ 2*d := by
  by_cases b : 0 < J
  · have e := price_one d b p
    have t := zero_lt_one.trans_le e
    by_cases z : ‖f x‖ = 0
    · have k (i : Fin J) : ¬price d J R * ‖f (trial R j i)‖ < ‖f x‖ :=
        not_lt_of_ge (z.le.trans (by positivity))
      simp [k]
    obtain ⟨P,a,y⟩ := u
    let B := (7:ℝ)^d * (‖f x‖/price d J R)
    have g : (2*d+1:ℕ) * (B*(3*(J:ℝ)*R)^(2*d)) < ‖eval (x:ℂ) P‖ := by
      rw [y,norm_mul,norm_pow,Complex.norm_of_nonneg (zero_le_one.trans w)]
      apply lt_of_lt_of_le _ (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ w))
      have o := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
      suffices (2*d+1:ℕ) * (B*(3*(J:ℝ)*R)^(2*d)) = ‖f x‖/2 by rw [this]; linarith
      unfold B
      field_simp
      unfold price
      push_cast
      ring
    refine le_trans (Finset.card_le_card ?_) (few_small p h j P a g)
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [y,norm_mul,norm_pow,Complex.norm_of_nonneg (v i).1]
    exact mul_le_mul (pow_le_pow_left₀ (v i).1 (v i).2 _) ((le_div_iff₀' t).mpr
      (Finset.mem_filter.mp hi).2.le) (norm_nonneg _) (by positivity)
  exact (Finset.card_filter_le _ _).trans (by simp; omega)

end ExactContacts.Fluctuation
