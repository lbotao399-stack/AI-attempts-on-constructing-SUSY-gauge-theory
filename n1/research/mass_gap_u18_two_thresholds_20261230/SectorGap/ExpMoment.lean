import SectorGap.ExpCut
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Certified exponential moments of a signed insertion

The upper and lower estimates use both its signed moment and an
absolute moment. Relative error for a positive weight alone is
insufficient to give relative error after cancellations.
-/

noncomputable section
open MeasureTheory

namespace SectorGap.ExpCut

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace Ω] [CompactSpace Ω] {μ : Measure Ω}

structure Tilt (Ω : Type*) [TopologicalSpace Ω] where
  S : Ω → ℝ
  M : ℝ
  t : ℝ
  cont : Continuous S
  bound : ∀ x, |S x| ≤ M

namespace Tilt

variable (D : Tilt Ω) {w z : Ω → ℝ} {r : ℝ}

def actual (μ : Measure Ω) (w : Ω → ℝ) : ℝ := ∫ x, Real.exp (D.t * D.S x) * w x ∂μ
def poly (r : ℝ) (x : Ω) := price D.M D.t r (D.S x)
def moment (μ : Measure Ω) (w : Ω → ℝ) (r : ℝ) : ℝ := ∫ x, D.poly r x * w x ∂μ
def lower (μ : Measure Ω) (w : Ω → ℝ) (r : ℝ) : ℝ :=
  D.moment μ w r - r * D.moment μ (fun x => |w x|) r

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω] in
theorem poly_cont (r : ℝ) : Continuous (D.poly r) := by
  unfold poly price part
  refine continuous_const.mul (continuous_finset_sum _ fun j _ => ?_)
  exact ((continuous_const.add (continuous_const.mul D.cont)).pow j).div_const _

theorem price_bdd (hw : Integrable w μ) (r : ℝ) :
    Integrable (fun x => D.poly r x * w x) μ := by
  apply hw.bdd_mul (D.poly_cont r).aestronglyMeasurable
  obtain ⟨B,b⟩ := (isCompact_range (D.poly_cont r)).isBounded.exists_norm_le
  exact ⟨B,fun x => b _ (Set.mem_range_self x)⟩

theorem actual_bdd (hw : Integrable w μ) :
    Integrable (fun x => Real.exp (D.t * D.S x) * w x) μ := by
  have c : Continuous (fun x => Real.exp (D.t * D.S x)) :=
    (continuous_const.mul D.cont).rexp
  apply hw.bdd_mul c.aestronglyMeasurable
  obtain ⟨B,b⟩ := (isCompact_range c).isBounded.exists_norm_le
  exact ⟨B,fun x => b _ (Set.mem_range_self x)⟩

omit [OpensMeasurableSpace Ω] [CompactSpace Ω] in
theorem nonneg (hz : ∀ x, 0 ≤ z x) :
    0 ≤ D.actual μ z :=
  integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (hz x)

theorem sandwich (iz : Integrable z μ) (hz : ∀ x, 0 ≤ z x) (hr : 0 < r) :
    D.moment μ z r ≤ D.actual μ z ∧ D.actual μ z ≤ (1+r) * D.moment μ z r := by
  constructor
  · exact integral_mono (D.price_bdd iz r) (D.actual_bdd iz)
      fun x => mul_le_mul_of_nonneg_right (bounds (D.bound x) _ hr).1 (hz x)
  · unfold moment actual
    rw [← integral_const_mul]
    apply integral_mono (D.actual_bdd iz) ((D.price_bdd iz r).const_mul _)
    intro x
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bounds (D.bound x) _ hr).2 (hz x)

theorem signed (iw : Integrable w μ) (hr : 0 < r) :
    |D.actual μ w - D.moment μ w r| ≤ r * D.moment μ (fun x => |w x|) r := by
  unfold actual moment
  rw [← integral_sub (D.actual_bdd iw) (D.price_bdd iw r),← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((D.price_bdd iw.abs r).const_mul r) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have b := bounds (D.bound x) D.t hr
  unfold poly
  rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr b.1),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [b.2]

theorem lower_bounds (iw : Integrable w μ) (hr : 0 < r) :
    D.actual μ w - 2*r * D.actual μ (fun x => |w x|) ≤ D.lower μ w r ∧
    D.lower μ w r ≤ D.actual μ w := by
  unfold lower
  have a := abs_le.mp (D.signed iw hr)
  have b := mul_le_mul_of_nonneg_left
    (D.sandwich iw.abs (fun x => abs_nonneg _) hr).1 hr.le
  constructor <;> linarith

/-- A strict finite margin always admits a finite test. There is no
claim that the accuracy is uniform in the insertion or the cutoff. -/
theorem witness (iz : Integrable z μ) (hz : ∀ x, 0 ≤ z x) (pz : 0 < D.actual μ z)
    (iw : Integrable w μ) {c : ℝ} (hc : 0 < c) (h : c * D.actual μ z ≤ D.actual μ w) :
    ∃ r ∈ Set.Ioc (0:ℝ) 1, c/2 * D.moment μ z r ≤ D.lower μ w r := by
  let B := D.actual μ (fun x => |w x|)
  have hb : 0 ≤ B := D.nonneg (fun x => abs_nonneg (w x))
  let r := min 1 (c * D.actual μ z / (4*(B+1)))
  have hr : 0 < r := by unfold r; positivity
  have e : r * (4*(B+1)) ≤ c * D.actual μ z :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have e' : 2*r*B ≤ c/2 * D.actual μ z := by linarith only [e,hr]
  have a := (D.lower_bounds iw hr).1
  have b := mul_le_mul_of_nonneg_left (D.sandwich iz hz hr).1 hc.le
  refine ⟨r,⟨hr,min_le_left _ _⟩,?_⟩
  dsimp [B] at e'
  linarith only [a,b,e',h]

theorem sound (iz : Integrable z μ) (hz : ∀ x, 0 ≤ z x) (iw : Integrable w μ)
    {b : ℝ} (hb : 0 < b) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (h : b * D.moment μ z r ≤ D.lower μ w r) :
    b/2 * D.actual μ z ≤ D.actual μ w := by
  have a := (D.sandwich iz hz hr.1).2
  have m : 0 ≤ D.moment μ z r :=
    integral_nonneg fun x => mul_nonneg (positive (D.bound x) D.t hr.1).le (hz x)
  have e : D.actual μ z ≤ 2 * D.moment μ z r :=
    a.trans (mul_le_mul_of_nonneg_right (by linarith [hr.2]) m)
  have f := mul_le_mul_of_nonneg_left e hb.le
  have g := (D.lower_bounds iw hr.1).2
  linarith only [h,f,g]

end Tilt
end SectorGap.ExpCut

#print axioms SectorGap.ExpCut.Tilt.poly_cont
#print axioms SectorGap.ExpCut.Tilt.price_bdd
#print axioms SectorGap.ExpCut.Tilt.actual_bdd
#print axioms SectorGap.ExpCut.Tilt.nonneg
#print axioms SectorGap.ExpCut.Tilt.sandwich
#print axioms SectorGap.ExpCut.Tilt.signed
#print axioms SectorGap.ExpCut.Tilt.lower_bounds
#print axioms SectorGap.ExpCut.Tilt.witness
#print axioms SectorGap.ExpCut.Tilt.sound
