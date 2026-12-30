import XuGap.WardMassOrderCross

/-!
# Symmetrizing the comparison pays one square of the affinity
-/

noncomputable section
open MeasureTheory
namespace XuGap.WardMassOrder

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {p q f : X → ℝ} {c : ℝ}

def middle (p q : X → ℝ) (x : X) := Real.sqrt (p x * q x)

omit [MeasurableSpace X] in
theorem pair_amgm (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (x y : X) (z : ℝ) :
    2*z*(middle p q x * middle p q y) ≤
      z^2*(p x * q y) + p y * q x := by
  have hx := mul_nonneg (hp x) (hq y)
  have hy := mul_nonneg (hp y) (hq x)
  have h : middle p q x * middle p q y =
      Real.sqrt (p x * q y) * Real.sqrt (p y * q x) := by
    rw [middle,middle,← Real.sqrt_mul (mul_nonneg (hp x) (hq x)),← Real.sqrt_mul hx]
    congr 1
    ring
  rw [h]
  have hs := sq_nonneg (z*Real.sqrt (p x*q y) - Real.sqrt (p y*q x))
  rw [sub_sq,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy] at hs
  linarith only [hs]

omit [MeasurableSpace X] in
theorem pair_bound (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (f : X → ℝ)
    (hc : 0 ≤ c) (z : ℝ) (a : X × X) :
    2*z*(middle p q a.1 * middle p q a.2) ≤
      z^2*(hit p q f c a + hit p q f c a.swap) +
        (p a.1 * q a.2 + p a.2 * q a.1) := by
  rcases a with ⟨x,y⟩
  rw [hit_at,hit_at]
  simp only [Prod.swap_prod_mk]
  have hx := mul_nonneg (hp x) (hq y)
  have hy := mul_nonneg (hp y) (hq x)
  have ux := mul_nonneg (sq_nonneg z) hx
  have uy := mul_nonneg (sq_nonneg z) hy
  have h1 := pair_amgm hp hq x y z
  have h2 := pair_amgm hp hq y x z
  rw [mul_comm (middle p q y) (middle p q x)] at h2
  split_ifs with H K L
  · linarith only [h1,hx,uy]
  · linarith only [h1,hx]
  · linarith only [h2,hy]
  · linarith only [H,L,hc]

#print axioms XuGap.WardMassOrder.middle
#print axioms XuGap.WardMassOrder.pair_amgm
#print axioms XuGap.WardMassOrder.pair_bound

end XuGap.WardMassOrder
