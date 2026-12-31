import ChargeLimit.CurrentCut
import ChargeLimit.CurrentDecay

/-! Uniform estimate near the coincidence. The singularity is
never integrated on the time-zero slice. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}

/-- A coarse consequence of a degree 7+ε estimate and boundedness
off the origin, in the equivalent time-plus-space norm. -/
structure Growth (j : Current) (C : ℝ) : Prop where
  cost : 0 ≤ C
  bound : ∀ t, 0 < t → ∀ z, |j t z| ≤ C / (min 2 (t+‖z‖))^8

lemma Growth.tail (d : Growth j C) (ht : 1 ≤ t) (z : Space) : |j t z| ≤ C := by
  have hv : 1 ≤ min 2 (t+‖z‖) := le_min (by norm_num) (le_add_of_le_of_nonneg ht (norm_nonneg _))
  exact (d.bound _ (zero_lt_one.trans_le ht) _).trans
    (div_le_self d.cost (one_le_pow₀ hv))

lemma Growth.slice (d : Growth j C) (hh : h ∈ Ioc (0:ℝ) 1)
    (ht : h ≤ t) {z : Space} (hz : ‖z‖ ≤ 1) :
    |j t z| ≤ C / (h+‖z‖)^8 := by
  refine (d.bound _ (hh.1.trans_le ht) _).trans (div_le_div_of_nonneg_left d.cost
    (pow_pos (add_pos_of_pos_of_nonneg hh.1 (norm_nonneg _)) _) ?_)
  exact pow_le_pow_left₀ (add_nonneg hh.1.le (norm_nonneg _))
    (le_min (by linarith [hh.2]) (add_le_add_left ht _)) _

lemma absorb (hb : 0 ≤ B) (hc : 0 ≤ C) (hR : 0 < R) (hh : 0 < h) (z : Space) :
    B * ‖z‖^2 / R^2 * (C / (h+‖z‖)^8) ≤ B*C / (R^2 * (h+‖z‖)^6) := by
  have h₁ : 0 < h + ‖z‖ := by positivity
  have h₂ := pow_le_pow_left₀ (norm_nonneg z) (le_add_of_nonneg_left hh.le) 2
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ hb) (sq_nonneg R)) (by positivity : 0 ≤ C/(h+‖z‖)^8)).trans_eq ?_
  field_simp

lemma near_point (a : Local ζ) (w : Window χ B) (d : Growth j C)
    (hR : 0 < R) (hh : h ∈ Ioc (0:ℝ) 1) (ht : h ≤ t) (z : Space) :
    |ζ z * (scale χ R z-1) * j t z| ≤ B*C / (R^2 * (h+‖z‖)^6) := by
  have hb := w.cost
  have hc := d.cost
  have hp := hh.1
  rcases le_total 1 ‖z‖ with hz|hz
  · rw [a.zero _ hz,zero_mul,zero_mul,abs_zero]
    positivity
  rw [abs_mul,abs_mul,abs_of_nonneg (a.range z).1]
  have hx := (mul_le_of_le_one_left (abs_nonneg _) (a.range z).2).trans (w.difference hR z)
  exact (mul_le_mul hx (d.slice hh ht hz) (abs_nonneg _) (by positivity)).trans
    (absorb hb hc hR hp z)

theorem near_bound (a : Local ζ) (w : Window χ B) (d : Growth j C)
    (hR : 0 < R) (hh : h ∈ Ioc (0:ℝ) 1) (ht : h ≤ t) (hj : Continuous (j t)) :
    |panel χ j R t - read ζ j t - read (away ζ χ R) j t| ≤
      (B*C * cost) * h⁻¹^3 / R^2 := by
  rw [cut a w hR hj]
  exact decay_bound hh.1 (near_point a w d hR hh ht)

end ChargeLimit.VacuumSign
