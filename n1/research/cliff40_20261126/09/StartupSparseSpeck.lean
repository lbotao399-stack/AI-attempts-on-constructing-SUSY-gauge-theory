import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
namespace StartupSparseSpeck
open scoped BigOperators

/-- SU(2) curvature-coordinate matching residue, with a the scalar
quaternion component and k2=1-a^2. -/
theorem su2_surplus (a : ℝ) :
    1-a-(1-a^2)/2-(1-a^2)^2/8 = (1-a)^3*(a+3)/8 := by
  ring

theorem su2_surplus_pos (a : ℝ) (ha : -1 ≤ a) (hb : a < 1) :
    0 < 1-a-(1-a^2)/2-(1-a^2)^2/8 := by
  rw [su2_surplus]
  exact div_pos (mul_pos (pow_pos (sub_pos.mpr hb) _) (by linarith)) (by norm_num)

/-- If all registered activities vanish, a nonempty inventory cover cannot pay. -/
theorem zero_nonempty_cover {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (hs : s.Nonempty) (w : ι → ℝ) (hw : ∀ i, w i = 0) :
    (∏ i ∈ s, w i) = 0 := by
  obtain ⟨i, hi⟩ := hs
  exact Finset.prod_eq_zero hi (hw i)

/-- Startup forced money with an additional per-inventory log fee. -/
theorem forced_fee (beta charge gain fee budget : ℝ) (n : ℕ)
    (hb : 0 ≤ beta) (hc : (n:ℝ)*gain ≤ charge)
    (h : fee + budget ≤ beta*gain) :
    Real.exp (-beta*charge) * Real.exp (fee*n) ≤ Real.exp (-budget*n) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_left hc hb
  have h2 := mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ) by positivity)
  nlinarith

/-- Three finite differences recover the quadratic coefficients, including
the diagonal and mixed term; identical algebra for every derivative jet. -/
theorem recover_quadratic (c b d e f k x : ℝ) :
    let p (u v : ℝ) := c+b*u+d*v+e*u^2+f*u*v+k*v^2
    p x 0 - p (-x) 0 = 2*b*x ∧
    p x 0 + p (-x) 0 - 2*p 0 0 = 2*e*x^2 ∧
    p x x - p x 0 - p 0 x + p 0 0 = f*x^2 := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- Errors at the actual finite-difference nodes: coefficient amplitudes
are prices for each signed coefficient, not just their combined value. -/
theorem mixed_node_bound (p q r s C : ℝ)
    (hp : |p| ≤ C) (hq : |q| ≤ C) (hr : |r| ≤ C) (hs : |s| ≤ C) :
    |p-q-r+s| ≤ 4*C := by
  have h1 : |p-q-r+s| ≤ |p-q-r|+|s| := abs_add_le _ _
  have h2 : |p-q-r| ≤ |p-q|+|r| := abs_sub (p-q) r
  have h3 : |p-q| ≤ |p|+|q| := abs_sub p q
  linarith


/-- High-degree tail after inflating the physical argument for the
coefficient/read proof fee, not the physical source radius. -/
theorem tail_inflation {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (d : ι → ℕ) (q : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hd : ∀ i ∈ s, 3 ≤ d i) :
    (∑ i ∈ s, a i*q^(d i)) ≤ q^3 * ∑ i ∈ s, a i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm (q^3)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq1 (hd i hi)) (ha i)

/-- Distinct per-bond cutoff reads are bounded by total monomial degree,
even when several Lie color entries belong to one bond. -/
theorem support_card_le_degree {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (g : ι → κ) (d : ι → ℕ) (hd : ∀ i ∈ s, 1 ≤ d i) :
    (s.image g).card ≤ ∑ i ∈ s, d i := by
  calc
    _ ≤ s.card := Finset.card_image_le
    _ = ∑ i ∈ s, (1:ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum hd

/-- Guard replacement for monomials is exact on full tickets where all
guard factors are one. Outside this ticket the representatives may differ. -/
theorem guarded_terms_eq {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (T : ι → Finset κ) (f : ι → ℝ) (g : κ → ℝ)
    (hg : ∀ i ∈ s, ∀ e ∈ T i, g e = 1) :
    (∑ i ∈ s, f i * ∏ e ∈ T i, g e) = ∑ i ∈ s, f i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.prod_eq_one (hg i hi), mul_one]

#print axioms su2_surplus
#print axioms su2_surplus_pos
#print axioms zero_nonempty_cover
#print axioms forced_fee
#print axioms recover_quadratic
#print axioms mixed_node_bound
#print axioms tail_inflation
#print axioms support_card_le_degree
#print axioms guarded_terms_eq
end StartupSparseSpeck
