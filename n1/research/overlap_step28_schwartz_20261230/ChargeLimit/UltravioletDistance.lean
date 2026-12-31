import ChargeLimit.UltravioletLocate

/-! Replace the external probe radius by actual Euclidean distance.
The logarithmic correction is retained with the same power. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}
variable {b B d : ℝ}

def distance (y : Points 2) := dist (y 0) (y 1)

lemma Separated.bounds {y : Points 2} (h : Separated b B r y) :
    2*b*r ≤ distance y ∧ distance y ≤ 2*B*r := by
  rw [distance,dist_eq_norm]
  have he := (Real.le_norm_self _).trans (PiLp.norm_apply_le (y 0 - y 1) 3)
  rw [PiLp.sub_apply] at he
  exact ⟨by linarith [h.later,h.earlier],(norm_sub_le _ _).trans (by linarith [h.left,h.right])⟩

lemma log_comparison (hr : 0 < r) (hr' : r ≤ 1) (hd : 0 < d) (he : d^2 ≤ r) :
    Real.log r ^ 2 ≤ 4 * Real.log d ^ 2 := by
  have hl := Real.log_le_log (sq_pos_of_pos hd) he
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  nlinarith [Real.log_nonpos hr.le hr']

lemma distance_factor (hb : 0 < b) (hr : 0 < r) (hr' : r ≤ 1)
    (hu : (2*B)^2 * r ≤ 1) (hl : 2*b*r ≤ d) (hd : d ≤ 2*B*r) :
    (2*b)^6 / 4 * factor r ≤ factor d := by
  have hp : 0 < d := lt_of_lt_of_le (by positivity) hl
  have he : d^2 ≤ r := by
    refine (pow_le_pow_left₀ hp.le hd 2).trans ?_
    rw [mul_pow,sq r,← mul_assoc]
    exact mul_le_of_le_one_left hr.le hu
  rw [factor,factor]
  have hw := log_comparison hr hr' hp he
  calc
    _ = (Real.log r ^ 2 / 4) * (2*b*r)^6 := by ring
    _ ≤ _ := mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hl 6)
      (by positivity) (sq_nonneg _)

end ChargeLimit.Ultraviolet
