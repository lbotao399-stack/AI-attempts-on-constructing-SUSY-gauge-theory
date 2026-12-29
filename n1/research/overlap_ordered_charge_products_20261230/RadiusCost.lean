import Mathlib

/-!
# Domination of the time-profile cost by the separated radius

The ambient radius and p need not be integral. The logarithmic factor
is kept until the last comparison with a strictly larger power.
-/
noncomputable section
open Filter Real
namespace LocalCharge

def weight (p t : ℝ) : ℝ := t ^ ((1:ℝ)/2 - p)
def bill (p t : ℝ) : ℝ := t ^ (7*p/4)
def scale (p t : ℝ) : ℝ := Real.exp (bill p t)

theorem weight_pos {t : ℝ} (ht : 0 < t) (p : ℝ) : 0 < weight p t := by
  exact Real.rpow_pos_of_pos ht _

theorem weight_anti {t u p : ℝ} (hp : 2 ≤ p) (ht : 0 < t) (tu : t ≤ u) :
    weight p u ≤ weight p t :=
  Real.rpow_le_rpow_of_nonpos ht tu (by linarith)

theorem log_cube {t p : ℝ} (ht : 1 ≤ t) (hp : 2 ≤ p) :
    (Real.log t)^3 ≤ (12/p)^3 * t ^ (p/4) := by
  have t0 : 0 < t := by linarith
  have p0 : 0 < p := by linarith
  have b := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos t0 (p/12))
  rw [Real.log_rpow t0] at b
  have r : Real.log t ≤ (12/p) * t^(p/12) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ p0]
    nlinarith only [b]
  have e : (t ^ (p/12))^3 = t^(p/4) := by
    rw [← Real.rpow_mul_natCast t0.le]
    congr 1
    norm_num
    ring
  have y := pow_le_pow_left₀ (Real.log_nonneg ht) r 3
  rwa [mul_pow, e] at y

theorem envelope {p t : ℝ} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    t^(3*p/2) * (Real.log t)^3 ≤ (12/p)^3 * bill p t := by
  have t0 : 0 < t := by linarith
  apply (mul_le_mul_of_nonneg_left (log_cube ht hp) (Real.rpow_pos_of_pos t0 (3*p/2)).le).trans
  rw [mul_left_comm, ← Real.rpow_add t0, show 3*p/2 + p/4 = 7*p/4 by ring]
  exact le_rfl

theorem bill_log {p t : ℝ} (hp : 2 ≤ p) (ht : 1 ≤ t) : Real.log t ≤ bill p t := by
  have a := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
  exact (show Real.log t ≤ t by linarith).trans
    (Real.self_le_rpow_of_one_le ht (by linarith))

#print axioms LocalCharge.weight
#print axioms LocalCharge.bill
#print axioms LocalCharge.scale
#print axioms LocalCharge.weight_pos
#print axioms LocalCharge.weight_anti
#print axioms LocalCharge.log_cube
#print axioms LocalCharge.envelope
#print axioms LocalCharge.bill_log
end LocalCharge
