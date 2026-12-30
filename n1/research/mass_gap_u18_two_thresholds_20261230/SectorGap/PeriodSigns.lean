import SectorGap.ExpList

/-!
# Deciding a strict real sign from two finite lists

One can afford an arbitrarily small tolerance depending on the box
and the word. The reverse implication also holds at either sign of
the coupling. No nonzero lower bound is needed before choosing it.
-/

noncomputable section
open MeasureTheory
namespace SectorGap
namespace ExpCut.Tilt
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace Ω] [CompactSpace Ω] {μ : Measure Ω}
  (D : Tilt Ω) {w : Ω → ℝ}

theorem sign (iw : Integrable w μ) :
    0 < D.actual μ w ↔ ∃ r ∈ Set.Ioc (0:ℝ) 1, 0 < D.discount μ w r := by
  constructor
  · intro h
    let B := D.actual μ (fun x => |w x|)
    have hb : 0 ≤ B := D.nonneg (fun x => abs_nonneg (w x))
    let r := min 1 (D.actual μ w / (4*(B+1)))
    have hr : 0 < r := by unfold r; positivity
    have e : r * (4*(B+1)) ≤ D.actual μ w :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    refine ⟨r, ⟨hr,min_le_left _ _⟩, ?_⟩
    rw [D.discount_eq iw]
    apply lt_of_lt_of_le _ (D.lower_bounds iw hr).1
    change 0 < D.actual μ w - 2*r*B
    linarith only [e, hr, h]
  · rintro ⟨r, hr, hu⟩
    rw [D.discount_eq iw] at hu
    exact hu.trans_le (D.lower_bounds iw hr.1).2
end ExpCut.Tilt

namespace PeriodBaire

/-- Test the two signs on each coordinate, through an arbitrary
predicate whose meaning is strict positivity of the shifted real part. -/
theorem four {z : ℂ} {R : ℝ} {T : ℂ → Prop}
    (h : ∀ a, T a ↔ 0 < R + (a * z).re) :
    T 1 ∧ T (-1) ∧ T Complex.I ∧ T (-Complex.I) ↔
      |z.re| < R ∧ |z.im| < R := by
  simp only [h, one_mul, neg_mul, Complex.neg_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg, abs_lt]
  constructor
  · rintro ⟨a,b,c,d⟩
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨a,b⟩,c,d⟩
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem norm_to_parts {z : ℂ} {C : ℝ} (h : ‖z‖ ≤ C) :
    |z.re| < C+1 ∧ |z.im| < C+1 :=
  ⟨(Complex.abs_re_le_norm z).trans_lt (h.trans_lt (lt_add_one C)),
    (Complex.abs_im_le_norm z).trans_lt (h.trans_lt (lt_add_one C))⟩

theorem parts_to_norm {z : ℂ} {R : ℝ} (h : |z.re| < R ∧ |z.im| < R) : ‖z‖ ≤ R + R :=
  (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add h.1.le h.2.le)

end PeriodBaire
end SectorGap
#print axioms SectorGap.ExpCut.Tilt.sign
#print axioms SectorGap.PeriodBaire.four
#print axioms SectorGap.PeriodBaire.norm_to_parts
#print axioms SectorGap.PeriodBaire.parts_to_norm
