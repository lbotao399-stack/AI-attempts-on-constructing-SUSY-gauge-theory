import ObserverDiagonal

/-! Four centered slots in source order. The charge partners are adjacent
in the signed complete reading, and interlaced in the covariance reading.
All entries here include their physical slot factors. -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace XuGap.ObserverRank
set_option maxHeartbeats 1200000

/-- Upper triangle in the order 12,13,14,23,24,34. -/
def pfFour (x y z u v w : ℂ) : ℂ := x*w-y*v+z*u

def complete (a b : ℝ) (z w : ℂ) : ℝ := a*b + ‖z‖^2 + ‖w‖^2

theorem complete_sign (a b : ℝ) (z w : ℂ) :
    -pfFour (-a) z w (-conj w) (conj z) b = ↑(complete a b z w) := by
  simp only [pfFour,complete,Complex.ofReal_add,Complex.ofReal_mul,mul_neg,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  ring

theorem complete_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z w : ℂ) :
    ‖z‖^2 ≤ complete a b z w := by
  unfold complete
  linarith [mul_nonneg ha hb,sq_nonneg ‖w‖]

theorem product_bound {a b c d : ℝ} {x y : ℂ}
    (hx : ‖x‖^2 ≤ a*c) (hy : ‖y‖^2 ≤ b*d) (had : 0 ≤ a*d) (hcb : 0 ≤ c*b) :
    2*‖x*y‖ ≤ a*d+c*b := by
  rw [norm_mul]
  have h := mul_le_mul hx hy (sq_nonneg _) ((sq_nonneg _).trans hx)
  apply le_of_sq_le_sq _ (add_nonneg had hcb)
  nlinarith [sq_nonneg (a*d-c*b)]

theorem interlaced_bound {a b c d : ℝ} {x y : ℂ} (z z' w w' s t : ℂ)
    (hx : ‖x‖^2 ≤ a*c) (hy : ‖y‖^2 ≤ b*d) (had : 0 ≤ a*d) (hcb : 0 ≤ c*b) :
    2 * ‖pfFour s x w (conj w') y (conj t) - s*conj t‖ ≤
      complete a d z w + complete c b z' w' := by
  have h := norm_sub_le (w*conj w') (x*y)
  rw [norm_mul w, Complex.norm_conj] at h
  rw [show pfFour s x w (conj w') y (conj t) - s*conj t =
      w*conj w' - x*y by unfold pfFour; ring]
  unfold complete
  linarith [product_bound hx hy had hcb,sq_nonneg (‖w‖-‖w'‖),
    sq_nonneg ‖z‖,sq_nonneg ‖z'‖]

variable {ι : Type*} [Fintype ι]

theorem summed_interlaced (s : ι → ℂ) (w : ι → ι → ℂ) (p : ι → ι → ℝ)
    (h : ∀ i j, 2 * ‖w i j - s i * conj (s j)‖ ≤ p i j + p j i) :
    ‖∑ i, s i‖^2 ≤ (∑ i, ∑ j, w i j).re + ∑ i, ∑ j, p i j := by
  have hb (i j) : 2 * ((s i * conj (s j)).re - (w i j).re) ≤ p i j+p j i := by
    have hh := Complex.re_le_norm (s i*conj (s j)-w i j)
    rw [Complex.sub_re,norm_sub_rev] at hh
    linarith [h i j]
  have ht := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hb i j))
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,← Complex.re_sum] at ht
  rw [← sum_mul,← map_sum (starRingEnd ℂ),Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,sum_comm (f := fun i j => p j i)] at ht
  linarith

#print axioms XuGap.ObserverRank.complete_sign
#print axioms XuGap.ObserverRank.complete_cost
#print axioms XuGap.ObserverRank.product_bound
#print axioms XuGap.ObserverRank.interlaced_bound
#print axioms XuGap.ObserverRank.summed_interlaced

end XuGap.ObserverRank
