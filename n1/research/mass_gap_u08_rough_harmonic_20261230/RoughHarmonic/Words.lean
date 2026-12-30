import RoughHarmonic.Quartets
import Mathlib.Analysis.Complex.Basic

/-!
# Whole-height absolute contractions

Only the squared norms on the two sets of orthogonal height components
are needed. The two masks can share heights. The joint coefficient
mask is allowed to depend on the draw.
-/
open MeasureTheory
namespace RoughHarmonic
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A paired height expansion with a common massive lower bound d.
The vectors of component lengths need not be the same at both ends. -/
def HeightRead (z : I → ℂ) (d q : ℝ) : Prop :=
  ∃ u v : I → ℝ, (∑ i, u i ^ 2) ≤ q ∧ (∑ i, v i ^ 2) ≤ q ∧
    ∀ i, d * ‖z i‖ ≤ u i * v i

theorem height_sum (z : I → ℂ) (d q : ℝ) (hz : HeightRead z d q) :
    d * (∑ i, ‖z i‖) ≤ q := by
  obtain ⟨u, v, hu, hv, h⟩ := hz
  rw [Finset.mul_sum]
  have hq : 0 ≤ q := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans hu
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  apply le_of_sq_le_sq _ hq
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ u v).trans
    ((mul_le_mul hu hv (by positivity) hq).trans_eq (by ring))

noncomputable def absoluteWord (z : I → ℂ) (t : J → ℂ) (m : I → J → ℂ) : ℝ :=
  ∑ i, ∑ j, ‖m i j * z i * t j‖

theorem masked_product (z : I → ℂ) (t : J → ℂ) (m : I → J → ℂ)
    (hm : ∀ i j, ‖m i j‖ ≤ 1) :
    absoluteWord z t m ≤ (∑ i, ‖z i‖) * ∑ j, ‖t j‖ := by
  unfold absoluteWord
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (hm i j) (norm_nonneg _)).trans_eq (one_mul _))
    (norm_nonneg _)

theorem two_read_price (z : I → ℂ) (t : J → ℂ) (m : I → J → ℂ) (d a b : ℝ)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : HeightRead z d (a*b)) (ht : HeightRead t d (a*b))
    (hm : ∀ i j, ‖m i j‖ ≤ 1) :
    d^2 * absoluteWord z t m ≤ a^2 * b^2 := by
  refine (mul_le_mul_of_nonneg_left (masked_product z t m hm) (sq_nonneg d)).trans ?_
  calc
    _ = (d * ∑ i, ‖z i‖) * (d * ∑ j, ‖t j‖) := by ring
    _ ≤ (a*b) * (a*b) := mul_le_mul (height_sum _ _ _ hz)
      (height_sum _ _ _ ht) (by positivity) (by positivity)
    _ = _ := by ring

/-- Average the pointwise price over the original conditional history.
The auxiliary law may be chosen separately at each gauge field. -/
theorem conditional_price {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (z : Ω → I → ℂ) (t : Ω → J → ℂ)
    (m : Ω → I → J → ℂ) (d a b : ℝ)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : ∀ y, HeightRead (z y) d (a*b)) (ht : ∀ y, HeightRead (t y) d (a*b))
    (hm : ∀ y i j, ‖m y i j‖ ≤ 1)
    (hi : Integrable (fun y => absoluteWord (z y) (t y) (m y)) ν) :
    d^2 * (∫ y, absoluteWord (z y) (t y) (m y) ∂ν) ≤ a^2 * b^2 := by
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ _ : Ω, a^2 * b^2 ∂ν := integral_mono (hi.const_mul _) (integrable_const _)
      (fun y => two_read_price _ _ _ _ _ _ hd ha hb (hz y) (ht y) (hm y))
    _ = _ := by simp

end RoughHarmonic

#print axioms RoughHarmonic.height_sum
#print axioms RoughHarmonic.masked_product
#print axioms RoughHarmonic.two_read_price
#print axioms RoughHarmonic.conditional_price
