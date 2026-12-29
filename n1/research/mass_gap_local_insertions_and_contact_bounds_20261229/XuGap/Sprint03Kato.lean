import XuGap.Sprint03Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smooth absolute values for signed real components of the raw coefficient.
The subtraction keeps the exact original support. A mixed defect is controlled
by two pure defects whose integrals are computed by Haar integration by parts. -/
noncomputable section
open MeasureTheory
namespace XuGap.Sprint03

def rad (e t : ℝ) := Real.sqrt (t ^ 2 + e ^ 2)
def soft (e t : ℝ) := rad e t - e
def slope₁ (e t : ℝ) := t / rad e t
def bend (e t : ℝ) := e ^ 2 / (rad e t) ^ 3

variable {e : ℝ}

theorem rad_pos (he : 0 < e) (t : ℝ) : 0 < rad e t := by
  unfold rad
  positivity

theorem rad_sq (e t : ℝ) : rad e t ^ 2 = t ^ 2 + e ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem rad_deriv (he : 0 < e) (t : ℝ) : HasDerivAt (rad e) (slope₁ e t) t := by
  have h := (((hasDerivAt_id' t).pow 2).add_const (e ^ 2)).sqrt (by dsimp; positivity)
  convert h using 1
  unfold slope₁ rad
  norm_num
  ring

theorem slope_deriv (he : 0 < e) (t : ℝ) : HasDerivAt (slope₁ e) (bend e t) t := by
  have h := (hasDerivAt_id' t).div (rad_deriv he t) (rad_pos he t).ne'
  convert h using 1
  unfold slope₁ bend
  have hpos := rad_pos he t
  field_simp
  linarith only [congrArg (fun z => z * rad e t ^ 3) (rad_sq e t)]

theorem soft_bounds (he : 0 < e) (t : ℝ) :
    0 ≤ soft e t ∧ soft e t ≤ |t| ∧ |t| ≤ soft e t + e ∧ |slope₁ e t| ≤ 1 ∧ 0 ≤ bend e t := by
  have hp := rad_pos he t
  have h := rad_sq e t
  have ha : |t| ≤ rad e t := by nlinarith [sq_abs t]
  unfold soft slope₁ bend
  refine ⟨by nlinarith [sq_nonneg t], ?_, by linarith, ?_, by positivity⟩
  · apply sub_le_iff_le_add.mpr
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_abs t, mul_nonneg he.le (abs_nonneg t)]
  · rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact ha

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Motion μ} {G D E K U V : Ω → ℝ}

theorem soft_along (he : 0 < e) (a : Along X G D) :
    Along X (fun x => soft e (G x)) (fun x => slope₁ e (G x) * D x) := by
  have c := continuous_iff_continuousAt.mpr (fun t => (rad_deriv he t).continuousAt)
  have d := continuous_iff_continuousAt.mpr (fun t => (slope_deriv he t).continuousAt)
  exact ⟨(c.comp a.val).sub continuous_const, (d.comp a.val).mul a.vel,
    fun x t => ((rad_deriv he _).comp t (a.diff x t)).sub_const e⟩

theorem slope_along (he : 0 < e) (a : Along X G D) :
    Along X (fun x => slope₁ e (G x)) (fun x => bend e (G x) * D x) := by
  have c := continuous_iff_continuousAt.mpr (fun t => (rad_deriv he t).continuousAt)
  have d := continuous_iff_continuousAt.mpr (fun t => (slope_deriv he t).continuousAt)
  have b : Continuous (bend e) := continuous_const.div (c.pow 3)
    (fun x => pow_ne_zero _ (rad_pos he x).ne')
  exact ⟨d.comp a.val, (b.comp a.val).mul a.vel,
    fun x t => (slope_deriv he _).comp t (a.diff x t)⟩

theorem slope_abs (he : 0 < e) (t z : ℝ) : |slope₁ e t * z| ≤ |z| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (soft_bounds he t).2.2.2.1

theorem defect_point (he : 0 < e) (t d f k : ℝ) :
    |bend e t * f * d + slope₁ e t * k| ≤ bend e t * d * d + bend e t * f * f + |k| := by
  refine (abs_add_le _ _).trans (add_le_add ?_ (slope_abs he _ _))
  have h := (soft_bounds he t).2.2.2.2
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_nonneg h (sq_nonneg (d+f)), mul_nonneg h (sq_nonneg d),
      mul_nonneg h (sq_nonneg f)]
  · nlinarith only [mul_nonneg h (sq_nonneg (d-f)), mul_nonneg h (sq_nonneg d),
      mul_nonneg h (sq_nonneg f)]

variable [BorelSpace Ω] [CompactSpace Ω] [IsFiniteMeasure μ]

theorem pure_defect (he : 0 < e) (a : Along X G D) (aa : Along X D U) :
    (∫ x, bend e (G x) * D x * D x ∂μ) ≤ ∫ x, |U x| ∂μ := by
  have h := (slope_along he a).ibp aa
  rw [← neg_eq_iff_eq_neg.mpr h, ← integral_neg]
  exact integral_mono (compact_L1 μ ((slope_along he a).val.mul aa.vel).neg)
    (compact_L1 μ aa.vel.abs) (fun x => (neg_le_abs _).trans (slope_abs he _ _))

theorem mixed_defect (he : 0 < e) (a : Along X G D) (aa : Along X D U)
    (b : Along Y G E) (bb : Along Y E V) (k : Along Y D K) :
    (∫ x, |bend e (G x) * E x * D x + slope₁ e (G x) * K x| ∂μ) ≤
      (∫ x, |U x| ∂μ) + (∫ x, |V x| ∂μ) + (∫ x, |K x| ∂μ) := by
  have i := compact_L1 μ ((slope_along he a).vel.mul a.vel)
  have j := compact_L1 μ ((slope_along he b).vel.mul b.vel)
  have l := compact_L1 μ k.vel.abs
  have q := integral_mono (compact_L1 μ ((slope_along he b).mul k).vel.abs)
    ((i.add j).add l) (fun x => defect_point he (G x) (D x) (E x) (K x))
  rw [integral_add' (i.add j) l, integral_add' i j] at q
  exact q.trans (add_le_add (add_le_add (pure_defect he a aa) (pure_defect he b bb)) le_rfl)

end XuGap.Sprint03
#print axioms XuGap.Sprint03.rad
#print axioms XuGap.Sprint03.soft
#print axioms XuGap.Sprint03.slope₁
#print axioms XuGap.Sprint03.bend
#print axioms XuGap.Sprint03.rad_pos
#print axioms XuGap.Sprint03.rad_sq
#print axioms XuGap.Sprint03.rad_deriv
#print axioms XuGap.Sprint03.slope_deriv
#print axioms XuGap.Sprint03.soft_bounds
#print axioms XuGap.Sprint03.soft_along
#print axioms XuGap.Sprint03.slope_along
#print axioms XuGap.Sprint03.slope_abs
#print axioms XuGap.Sprint03.defect_point
#print axioms XuGap.Sprint03.pure_defect
#print axioms XuGap.Sprint03.mixed_defect
