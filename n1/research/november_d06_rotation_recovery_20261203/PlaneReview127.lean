import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace D06R127PlaneReview

/-- The active-axis contact cancels: monotonicity of the strict two-arc kernel including q=0. -/
theorem kernel_antitone {g q x y : ℝ} (hg : 0 ≤ g) (hq : 0 ≤ q) (hxy : x ≤ y)
    (hx : 0 < g+q*x) (hy : 0 < g+q*y) :
    (4-y)/(g+q*y) ≤ (4-x)/(g+q*x) := by
  rw [div_le_div_iff₀ hy hx]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hq))]

/-- No joint spectral measure enters the two successive native-axis inequalities. -/
theorem peak_sequential {R T : Type*} (a : R → T → ℝ) (r0 : R) (t0 : T)
    (hr : ∀ r t, a r t ≤ a r0 t) (ht : ∀ t, a r0 t ≤ a r0 t0) :
    ∀ r t, a r t ≤ a r0 t0 := by
  intro r t; exact le_trans (hr r t) (ht t)

theorem rectangle_point {x D w t ε S : ℝ} (hw : 0 < w) (ht : 0 < t)
    (hm : w*t*x ≤ S) (hS : S ≤ D*(w*t+ε)) :
    x ≤ D*(1+ ε/(w*t)) := by
  have hp : 0 < w*t := mul_pos hw ht
  rw [show D*(1+ε/(w*t)) = D*(w*t+ε)/(w*t) by field_simp]
  rw [le_div_iff₀ hp]
  exact le_trans (by simpa [mul_comm] using hm) hS

theorem moving_bound {D ε a : ℝ} (hD : 0 ≤ D) (ha : 0 < a) (he : ε ≤ a) :
    D*(1+ε/a) ≤ 2*D := by
  have h1 : ε/a ≤ 1 := (div_le_one ha).mpr he
  linarith [mul_nonneg hD (sub_nonneg.mpr h1)]

theorem peak_from_min_window {N x J M : ℝ} (hN : 0 < N)
    (hlo : x/N^2 ≤ J) (hhi : J ≤ M/N^2) : x ≤ M :=
  (div_le_div_iff_of_pos_right (sq_pos_of_pos hN)).mp (le_trans hlo hhi)

theorem plane_dyadic_envelope {a b K ε : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a*b*(K*(1+ε/(a*b))) = K*(a*b+ε) := by
  field_simp

theorem max_splits {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1+a)*(1+b) ≤ (1+max a b)^2 := by
  have h1 : 1+a ≤ 1+max a b := by linarith [le_max_left a b]
  have h2 : 1+b ≤ 1+max a b := by linarith [le_max_right a b]
  rw [pow_two]
  exact mul_le_mul h1 h2 (by linarith) (by linarith [le_max_left a b])

theorem rectangle_floor {I J : Type*} (i : Finset I) (j : Finset J)
    (a : I → ℝ) (b : J → ℝ) (ε : ℝ) :
    (∑ x ∈ i, ∑ y ∈ j, (a x*b y+ε)) =
    (∑ x ∈ i, a x)*(∑ y ∈ j, b y)+(i.card:ℝ)*(j.card:ℝ)*ε := by
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [← Finset.sum_mul]
  ring

#print axioms kernel_antitone
#print axioms peak_sequential
#print axioms rectangle_point
#print axioms moving_bound
#print axioms peak_from_min_window
#print axioms plane_dyadic_envelope
#print axioms max_splits
#print axioms rectangle_floor
end D06R127PlaneReview
