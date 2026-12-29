import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Scalar steps in Fit, Division, Response and Ward, relative to the indicated bounds. -/
noncomputable section
open Set

namespace Overlap.Kinetic

/-- The real mass-coordinate map after the kinetic inversion, Fit (5). -/
theorem positive_fixed {u : ℝ} (hu : 0 < u) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Icc 0 (2 * u)))
    (hp : ∀ x ∈ Icc 0 (2 * u), 0 < f x ∧ f x ≤ 5 * u / 4)
    (hl : ∀ x ∈ Icc 0 (2 * u), ∀ y ∈ Icc 0 (2 * u),
         |f x - f y| ≤ 5 / 8 * |x - y|) :
    ∃! x, x ∈ Icc 0 (2 * u) ∧ 0 < x ∧ f x = x := by
  have hu' : (0:ℝ) ≤ 2 * u := by linarith
  have hz : 0 ∈ Icc (0:ℝ) (2 * u) := ⟨le_rfl, hu'⟩
  have he : 2 * u ∈ Icc (0:ℝ) (2 * u) := ⟨hu', le_rfl⟩
  have h0 : 0 ∈ Icc (f (2*u) - 2*u) (f 0 - 0) := by
    constructor
    · linarith [(hp _ he).2]
    · linarith [(hp _ hz).1]
  obtain ⟨x, hx, eq⟩ := intermediate_value_Icc' hu' (hc.sub continuousOn_id) h0
  change f x - x = 0 at eq
  have hfx : f x = x := sub_eq_zero.mp eq
  refine ⟨x, ⟨hx, hfx ▸ (hp x hx).1, hfx⟩, ?_⟩
  rintro y ⟨hy, _, hfy⟩
  have h := hl y hy x hx
  rw [hfy, hfx] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (y-x)] : |y-x| = 0))

theorem prescribed_mass {b m x : ℝ} (hb : 0 < b) (he : m / b = x) :
    x * b = m := by
  rw [← he, div_mul_cancel₀ _ hb.ne']

/-- From the fractional-linear disk bound to the logarithmic estimate. -/
theorem log_price {w A r t : ℝ} (hr : 0 < r)
    (ht' : t ≤ r/2) (hw : 0 ≤ w)
    (h : r * w ≤ t * (2*A + w)) :
    w ≤ 4 * A * t / r := by
  apply (le_div_iff₀ hr).mpr
  nlinarith [mul_le_mul_of_nonneg_right ht' hw]

theorem displacement {U U₀ K d : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ U)
    (hub : U ≤ 2 * U₀) (hd : |d| ≤ K * U^2) :
    |d| ≤ 4 * K * U₀^2 := by
  have hs := (sq_le_sq₀ hu (hu.trans hub)).mpr hub
  calc
    _ ≤ K * (2 * U₀)^2 := hd.trans (mul_le_mul_of_nonneg_left hs hK)
    _ = _ := by ring

/-- Same bare end for the two massless histories, Division (1). -/
theorem common_end {x y b : ℝ} (hx : |b - x| ≤ |x| / 399)
    (hy : |b - y| ≤ |y| / 399) : |y| ≤ 400 / 398 * |x| := by
  have h1 := abs_sub_abs_le_abs_sub b x
  have h2 := abs_sub_abs_le_abs_sub y b
  rw [abs_sub_comm y b] at h2
  linarith

/-- Compensated division acts only on the integrated numerator. -/
theorem division {v w z η : ℝ} (he : η ≤ 1/2) (hz : |z - 1| ≤ η)
    (hw : |w - v| ≤ η) : |w / z - v| ≤ 2 * η * (1 + |v|) := by
  have hz' : 1/2 ≤ z := by linarith [(abs_le.mp hz).1]
  have hη := (abs_nonneg _).trans hz
  have hpos : 0 < z := by linarith
  rw [div_sub' hpos.ne', mul_comm z v, abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  have h : |w - v*z| ≤ η * (1 + |v|) := by
    rw [show w-v*z = (w-v) + -(v*(z-1)) by ring]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_neg, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hz (abs_nonneg v)]
  nlinarith [mul_le_mul_of_nonneg_left hz' (show 0 ≤ η * (1 + |v|) by positivity)]

/-- Summation after estimating the derivative of each cosine mode, Response (1). -/
theorem modes (s : Finset ℕ) (v : ℕ → ℝ) (c e b : ℝ)
    (hv : ∀ j ∈ s, |v j| ≤ c * (j : ℝ)^2) (he : |e| ≤ b) :
    |(∑ j ∈ s, v j) + e| ≤ c * (∑ j ∈ s, (j : ℝ)^2) + b := by
  rw [Finset.mul_sum]
  exact (abs_add_le _ _).trans
    (add_le_add ((Finset.abs_sum_le_sum_abs v s).trans (Finset.sum_le_sum hv)) he)

theorem two_entries {x y a b E t : ℝ} (hx : |x-a| ≤ t) (hy : |y-b| ≤ t)
    (ha : |a| ≤ E) (hb : |y| ≤ E) : |x*y-a*b| ≤ 2*E*t := by
  rw [show x*y-a*b = (x-a)*y+a*(y-b) by ring]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul hx hb (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h2 := mul_le_mul ha hy (abs_nonneg _) ((abs_nonneg _).trans ha)
  linarith

/-- The signed determinant must retain at least half of the reference margin. -/
theorem ward {D D₀ P M t : ℝ} (hm : 0 < M) (hd : M ≤ |D₀|)
    (hh : |D - D₀| ≤ M / 2) (hp : |P| ≤ t) :
    D ≠ 0 ∧ |P / D| ≤ 2 * t / M := by
  have h := abs_sub_abs_le_abs_sub D₀ D
  rw [abs_sub_comm D₀ D] at h
  have hD : M ≤ 2 * |D| := by linarith
  have hpD : 0 < |D| := by linarith
  refine ⟨abs_pos.mp hpD, ?_⟩
  rw [abs_div, div_le_div_iff₀ hpD hm]
  nlinarith [mul_le_mul_of_nonneg_right hp hm.le,
    mul_le_mul_of_nonneg_left hD ((abs_nonneg _).trans hp)]

#print axioms positive_fixed
#print axioms prescribed_mass
#print axioms log_price
#print axioms displacement
#print axioms common_end
#print axioms division
#print axioms modes
#print axioms two_entries
#print axioms ward

end Overlap.Kinetic
