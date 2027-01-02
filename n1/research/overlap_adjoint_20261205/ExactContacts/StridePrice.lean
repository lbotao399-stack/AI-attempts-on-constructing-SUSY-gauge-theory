import ExactContacts.StrideInterpolation

/-!
# Uniform sublevel counts at every coarser scale of a single finite experiment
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
variable {M K : ℕ} {x : ℝ} {f : ℝ → ℂ} {D : ℝ → ℝ}

theorem stride_few [NeZero J] (p : 1 ≤ R) (j : Fin 4) (h : |x| ≤ 1) (w : 1 ≤ D x)
    (v : ∀ i : Fin J, 0 ≤ D (trial R j i) ∧ D (trial R j i) ≤ 7)
    (u : Section D d f) (b : J = K*M) :
    (Finset.univ.filter fun i : Fin J => price d K R * ‖f (trial R j i)‖ < ‖f x‖).card ≤ 2*d*M := by
  have y : 0 < K*M := by rw [←b]; exact NeZero.pos _
  have k := Nat.pos_of_mul_pos_right y
  have m := Nat.pos_of_mul_pos_left y
  have t := zero_lt_one.trans_le (price_one d k p)
  by_cases z : ‖f x‖ = 0
  · have a (i : Fin J) : ¬price d K R * ‖f (trial R j i)‖ < ‖f x‖ :=
      not_lt_of_ge (z.le.trans (by positivity))
    simp [a]
  obtain ⟨P,a,e⟩ := u
  let B := (7:ℝ)^d * (‖f x‖/price d K R)
  have g : (2*d+1:ℕ) * (B*(3*(K:ℝ)*R)^(2*d)) < ‖eval (x:ℂ) P‖ := by
    rw [e,norm_mul,norm_pow,Complex.norm_of_nonneg (zero_le_one.trans w)]
    apply lt_of_lt_of_le _ (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ w))
    have o := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
    suffices (2*d+1:ℕ) * (B*(3*(K:ℝ)*R)^(2*d)) = ‖f x‖/2 by rw [this]; linarith
    unfold B
    field_simp
    unfold price
    push_cast
    ring
  conv_rhs => rw [←Finset.card_range M]
  apply Finset.card_le_mul_card_image_of_maps_to (f:=fun i : Fin J => i.val%M)
    (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ m))
  intro r _
  by_contra! y
  obtain ⟨s,l,c⟩ := Finset.exists_subset_card_eq (show 2*d+1 ≤ _ from y)
  apply (not_le_of_gt g) (stride_polynomial p h j P a c b ?_ ?_)
  · exact fun i u k z => (Finset.mem_filter.mp (l u)).2.trans (Finset.mem_filter.mp (l z)).2.symm
  intro i hi
  have q := (Finset.mem_filter.mp (Finset.mem_filter.mp (l hi)).1).2
  rw [e,norm_mul,norm_pow,Complex.norm_of_nonneg (v i).1]
  exact mul_le_mul (pow_le_pow_left₀ (v i).1 (v i).2 _) ((le_div_iff₀' t).mpr q.le)
    (norm_nonneg _) (by positivity)

end ExactContacts.Fluctuation
