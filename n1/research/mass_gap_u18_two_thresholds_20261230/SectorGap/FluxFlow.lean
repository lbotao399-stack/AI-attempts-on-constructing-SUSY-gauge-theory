import SectorGap.FluxTaylor
import SectorGap.FluxFilter

/-!
# A scalar conservation estimate at separated positive times

At radius n⁵ and sampling time n⁻⁴ the near singularity costs O(1/n).
After cancelling two Taylor orders the far term costs O(1/n²).
-/

noncomputable section
open Set
namespace SectorGap.FluxTest

/-- The error allowed in the unit cylinder balance is C/n.
The first spatial derivative of the near weight costs n⁻¹⁰
times distance, with one further n for the quarter power loss. -/
structure Flow (n C f : ℝ) where
  large : 2 ≤ n
  pos : 0 ≤ C
  far : Far (C * n ^ 10)
  A : ℝ → ℝ
  near : ℝ → ℝ
  anchor : |A 1 - far.F 1 - f| ≤ C / n
  conservation : ∀ t ∈ Icc (1 / n ^ 4) 1, HasDerivAt A (far.h t + near t) t
  cost : ∀ t ∈ Icc (1 / n ^ 4) 1, |near t| ≤ 2 * (C / n ^ 9) / t ^ 3

variable {n C f : ℝ}

theorem near_scale (hn : 0 < n) (hC : 0 ≤ C) {s : ℝ} (hs : 1 / n ^ 4 ≤ s) :
    C / n ^ 9 / s ^ 2 ≤ C / n := by
  have hp : 0 < 1 / n ^ 4 := by positivity
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ C / n ^ 9)
    (pow_pos hp 2) (pow_le_pow_left₀ hp.le hs 2)).trans_eq ?_
  field_simp
  ring

theorem far_scale (hn : 2 ≤ n) (hC : 0 ≤ C) {s : ℝ} (hp : 0 ≤ s)
    (hs : s ≤ 12 / n ^ 4) : C * n ^ 10 * s ^ 3 ≤ 1728 * (C / n) := by
  have pn : 0 < n := by linarith
  calc
    _ ≤ C * n ^ 10 * (12 / n ^ 4) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hs 3) (by positivity)
    _ = 1728 * (C / n ^ 2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hC pn (by nlinarith : n ≤ n ^ 2)) (by norm_num)

theorem upper_time (hn : 2 ≤ n) : 12 / n ^ 4 ≤ 1 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn 4
  have pn : 0 < n := by linarith
  rw [div_le_iff₀ (by positivity : 0 < n ^ 4)]
  norm_num at h
  linarith

namespace Flow

variable (Z : Flow n C f)

theorem short {s : ℝ} (hs : s ∈ Icc (1 / n ^ 4) 1) :
    |(Z.A s - Z.far.F s) - (Z.A 1 - Z.far.F 1)| ≤ C / n := by
  have pn : 0 < n := by linarith [Z.large]
  have ps : 0 < s := lt_of_lt_of_le (by positivity : 0 < 1 / n ^ 4) hs.1
  have d (t : ℝ) (ht : t ∈ Icc s 1) :
      HasDerivAt (fun t => Z.A t - Z.far.F t) (Z.near t) t := by
    have eq := (Z.conservation t ⟨hs.1.trans ht.1,ht.2⟩).sub
      (Z.far.dF t ⟨ps.le.trans ht.1,ht.2⟩)
    simpa only [add_sub_cancel_left] using eq
  exact (near_bound (div_nonneg Z.pos (pow_pos pn 9).le) ps hs.2 d
    (fun t ht => Z.cost t ⟨hs.1.trans ht.1,ht.2⟩)).trans (near_scale pn Z.pos hs.1)

/-- Pointwise estimate before any average. The two coefficients are
exactly those of the far primitive, even without reflection symmetry. -/
theorem estimate {s : ℝ} (hs : s ∈ Icc (1 / n ^ 4) (12 / n ^ 4)) :
    |Z.A s - (f + Z.far.h 0 * s + Z.far.k 0 / 2 * s ^ 2)| ≤ 1730 * (C / n) := by
  have lo := (show 0 ≤ 1 / n ^ 4 by positivity).trans hs.1
  have hi := hs.2.trans (upper_time Z.large)
  have near := Z.short ⟨hs.1, hi⟩
  have far := (Z.far.remainder ⟨lo, hi⟩).trans (far_scale Z.large Z.pos lo hs.2)
  rw [abs_le] at near far ⊢
  have h := abs_le.mp Z.anchor
  constructor <;> linarith only [h.1,h.2,near.1,near.2,far.1,far.2]

end Flow

end SectorGap.FluxTest

#print axioms SectorGap.FluxTest.near_scale
#print axioms SectorGap.FluxTest.far_scale
#print axioms SectorGap.FluxTest.upper_time
#print axioms SectorGap.FluxTest.Flow.short
#print axioms SectorGap.FluxTest.Flow.estimate
