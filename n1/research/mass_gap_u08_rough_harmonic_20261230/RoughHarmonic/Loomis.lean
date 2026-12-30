import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The four-coordinate Loomis–Whitney inequality for counting measure

Eliminate one coordinate at a time. Cubing the sum before using
Hölder keeps all hypotheses polynomial, including when a line vanishes.
-/
namespace RoughHarmonic
variable {I : Type*}

theorem amgm_cube (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * (x*y*z) ≤ (x+y+z)^3 := by
  have h : 0 ≤ (x+y+z) * ((x-y)^2 + (y-z)^2 + (z-x)^2) / 2 +
      3 * (x*(y-z)^2 + y*(z-x)^2 + z*(x-y)^2) := by positivity
  linarith only [h]

theorem cyclic_cube (f a b c : I → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, f i ^ 3 ≤ p * a i * b i * c i)
    (hf : ∀ i, 0 ≤ f i) (i j k : I) :
    3 * (f i * f j * f k) ≤
      p * (a i * b j * c k + c i * a j * b k + b i * c j * a k) := by
  obtain ⟨hai,haj,hak⟩ := And.intro (ha i) (And.intro (ha j) (ha k))
  obtain ⟨hbi,hbj,hbk⟩ := And.intro (hb i) (And.intro (hb j) (hb k))
  obtain ⟨hci,hcj,hck⟩ := And.intro (hc i) (And.intro (hc j) (hc k))
  have hfj := hf j
  have hfk := hf k
  have hx : 0 ≤ p * a i * b j * c k := by positivity
  have hy : 0 ≤ p * c i * a j * b k := by positivity
  have hz : 0 ≤ p * b i * c j * a k := by positivity
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  calc
    _ = 27 * (f i ^ 3 * f j ^ 3 * f k ^ 3) := by ring
    _ ≤ 27 * ((p * a i * b i * c i) * (p * a j * b j * c j) *
        (p * a k * b k * c k)) := by
      have hij := mul_le_mul (h i) (h j) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul hij (h k) (by positivity)
        (by positivity)) (by norm_num)
    _ = 27 * ((p * a i * b j * c k) * (p * c i * a j * b k) *
        (p * b i * c j * a k)) := by ring
    _ ≤ _ := (amgm_cube _ _ _ hx hy hz).trans_eq (by ring)

/-- One factor is independent of the coordinate being summed out. -/
theorem line_elim [Fintype I] (f a b c : I → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, f i ^ 3 ≤ p * a i * b i * c i) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i)^3 ≤ p * (∑ i, a i) * (∑ i, b i) * ∑ i, c i := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      Finset.sum_le_sum (s := Finset.univ)
        (fun k _ => cyclic_cube f a b c p hp ha hb hc h hf i j k)))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hh
  linarith only [hh]

end RoughHarmonic

#print axioms RoughHarmonic.amgm_cube
#print axioms RoughHarmonic.cyclic_cube
#print axioms RoughHarmonic.line_elim
