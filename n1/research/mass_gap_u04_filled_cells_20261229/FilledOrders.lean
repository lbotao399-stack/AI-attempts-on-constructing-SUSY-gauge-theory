import XuGap.FilledBasic

/-!
# Summing the marked orders with no dependence on the total degree
-/

noncomputable section
open Real
namespace XuGap.Filled

/-- Cost of unrestricted assignment of distinguished hits,
with the exponential divisor. -/
theorem assignment (k : ℕ) : (k:ℝ)^k / k.factorial ≤ exp 1 ^ k := by
  rw [← exp_nat_mul, mul_one]
  exact pow_div_factorial_le_exp k (Nat.cast_nonneg _) k

/-- Order j is the part with j+2 occurrences. -/
def orders (s : Finset ℕ) (P D : ℝ) : ℝ :=
  ∑ j ∈ s, P^(j+1) * D^(j+2)

theorem orders_mono (s : Finset ℕ) {P D D' : ℝ}
    (hP : 0 ≤ P) (hD : 0 ≤ D) (h : D ≤ D') : orders s P D ≤ orders s P D' :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD h _)
    (pow_nonneg hP (j+1))

theorem orders_geom (s : Finset ℕ) {P D : ℝ} (hP : 0 ≤ P) (hD : 0 ≤ D)
    (h : P * D ≤ 1/2) : orders s P D ≤ 2 * P * D ^ 2 := by
  have hgeom : ∑ j ∈ s, (P * D)^j ≤ 2 := by
    refine (finite_geom s (mul_nonneg hP hD) (by linarith)).trans ?_
    have hd : 0 < 1 - P * D := by linarith
    rw [inv_le_iff_one_le_mul₀ hd]
    linarith
  calc
    _ = (∑ j ∈ s, (P*D)^j) * (P * D^2) := by
      unfold orders
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow, pow_add, pow_add]
      ring
    _ ≤ 2 * (P * D^2) := mul_le_mul_of_nonneg_right hgeom (by positivity)
    _ = _ := by ring

theorem orders_small (s : Finset ℕ) {P D : ℝ} (hP : 0 ≤ P) (hD : 0 ≤ D)
    (h : P * D ≤ 1/2) : orders s P D ≤ D := by
  refine (orders_geom s hP hD h).trans ?_
  linarith [mul_le_mul_of_nonneg_right h hD]

/-- The same labelled linear term and **all** higher orders at a root. -/
theorem raw_sum (s : Finset ℕ) {P T g q B : ℝ}
    (hP : 0 ≤ P) (hT : 0 ≤ T) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hg' : g ≤ B) (hq' : q ≤ B) (h : P * (2*B) ≤ 1/2) :
    T*q + orders s P (g+q) ≤ (T+2)*B := by
  have h' : P * (g+q) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (by linarith : g + q ≤ 2*B) hP).trans h
  linarith [orders_small s hP (add_nonneg hg hq) h', mul_le_mul_of_nonneg_left hq' hT]

#print axioms XuGap.Filled.assignment
#print axioms XuGap.Filled.orders
#print axioms XuGap.Filled.orders_mono
#print axioms XuGap.Filled.orders_geom
#print axioms XuGap.Filled.orders_small
#print axioms XuGap.Filled.raw_sum

end XuGap.Filled
