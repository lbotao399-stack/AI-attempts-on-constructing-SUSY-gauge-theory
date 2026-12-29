import TermSplit

noncomputable section
namespace Overlap.PhysicalDraw
set_option maxHeartbeats 1000000


open Finset

variable {ι A : Type*} [Ring A]

/-- Both first-order maps use the same grading involution. -/
theorem mixed_product (p d e : A → A)
    (hd : ∀ x y, d (x*y) = d x * y + p x * d y)
    (he : ∀ x y, e (x*y) = e x * y + p x * e y)
    (hadd : ∀ x y, d (x+y) = d x + d y)
    (x y : A) (hx : p x = x) (hex : p (e x) = -e x) :
    d (e (x*y)) - d (e x) * y =
      -(e x * d y) + d x * e y + x * d (e y) := by
  rw [he, hx, hadd, hd, hex, hd x, hx, neg_mul]
  abel

variable [Fintype ι]

/-- Antisymmetry makes the two ordered cross terms add. The coefficient stays left. -/
theorem skew_cross (B : ι → ι → A) (u v : ι → A)
    (sk : ∀ i j, B j i = -B i j) :
    (∑ i, ∑ j, B i j * (-(u j * v i) + u i * v j)) =
      (∑ i, ∑ j, B i j * (u i * v j)) + (∑ i, ∑ j, B i j * (u i * v j)) := by
  simp only [mul_add, sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sk, neg_mul_neg]

theorem double_deletion (p : A → A) (d : ι → A → A)
    (hd : ∀ i x y, d i (x*y) = d i x * y + p x * d i y)
    (hadd : ∀ i x y, d i (x+y) = d i x + d i y)
    (x y : A) (hx : p x = x) (hex : ∀ i, p (d i x) = -d i x)
    (B : ι → ι → A) (sk : ∀ i j, B j i = -B i j) :
    (∑ i, ∑ j, B i j * (d i (d j (x*y)) - d i (d j x) * y)) =
      ((∑ i, ∑ j, B i j * (d i x * d j y)) +
        (∑ i, ∑ j, B i j * (d i x * d j y))) +
      ∑ i, ∑ j, B i j * (x * d i (d j y)) := by
  have h (i j : ι) := mixed_product p (d i) (d j) (hd i) (hd j) (hadd i) x y hx (hex j)
  rw [← skew_cross B (fun i => d i x) (fun i => d i y) sk]
  simp only [h, mul_add, sum_add_distrib]

#print axioms Overlap.PhysicalDraw.mixed_product
#print axioms Overlap.PhysicalDraw.skew_cross
#print axioms Overlap.PhysicalDraw.double_deletion

end Overlap.PhysicalDraw
