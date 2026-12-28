import XuGap.WeakTower
import XuGap.AverageOperator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Weak integration by parts for a local time average

The k-th test already contains the physical factor (i/r)^k.
We only need absolute integrability of products of its derivatives
with bounded scalar matrix elements.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

def diffTest (r : ℝ) (f : TimeTest) : TimeTest :=
  (Complex.I / (r : ℂ)) • SchwartzMap.pderivCLM ℂ (1 : ℝ) f

def diffTests (r : ℝ) (f : TimeTest) : ℕ → TimeTest
  | 0 => f
  | n+1 => diffTest r (diffTests r f n)

variable {r : ℝ} (hr : 0 < r) (A : H →L[ℂ] H) (f : TimeTest)

include hr in
theorem ContinuumSector.integration (u v : S.resolution.smooth) :
    ⟪(X.fields.susy.P 0 u:H), S.average r A f v⟫_ℂ =
      ⟪(u:H),S.average r A f (X.fields.susy.P 0 v) + S.average r A (diffTest r f) v⟫_ℂ := by
  let d := SchwartzMap.pderivCLM ℂ (1 : ℝ) f
  let F (t : ℝ) := ⟪(u:H),S.timeOrbit r A t v⟫_ℂ
  let a (t : ℝ) := ⟪(X.fields.susy.P 0 u:H),S.timeOrbit r A t v⟫_ℂ
  let b (t : ℝ) := ⟪(u:H),S.timeOrbit r A t (X.fields.susy.P 0 v)⟫_ℂ
  have hf (t : ℝ) : HasDerivAt (⇑f) (d t) t := f.differentiableAt.hasDerivAt
  have ht (t : ℝ) : HasDerivAt F (↑r * Complex.I * (a t - b t)) t :=
    X.weak_slope 0 A u v r t
  have ha : Integrable (fun t => f t * a t) := S.weak_int r A f _ _
  have hb : Integrable (fun t => f t * b t) := S.weak_int r A f _ _
  have hi : Integrable (fun t => f t * (↑r * Complex.I * (a t - b t))) := by
    simp_rw [mul_left_comm (f _) ((r:ℂ) * Complex.I),mul_sub (f _)]
    exact (ha.sub hb).const_mul _
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hf ht hi
    (S.weak_int r A d u v) (S.weak_int r A f u v)
  simp_rw [mul_left_comm (f _) ((r:ℂ) * Complex.I),mul_sub (f _)] at h
  rw [integral_const_mul,integral_sub ha hb] at h
  rw [inner_add_right,S.average_inner,S.average_inner,S.average_inner]
  change (∫ t, f t * a t) = (∫ t, f t * b t) +
    ∫ t, ((Complex.I / (r:ℂ)) * d t) * F t
  simp_rw [mul_assoc (Complex.I / (r:ℂ)),integral_const_mul]
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  apply sub_eq_iff_eq_add'.mp
  rw [← neg_eq_iff_eq_neg.mpr h]
  generalize (∫ t, f t * a t) - (∫ t, f t * b t) = z
  symm
  rw [mul_neg,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hr',Complex.I_mul_I,neg_one_mul,neg_neg]

include hr in
theorem ContinuumSector.chain :
    TimeChain X (fun k => S.average r A (diffTests r f k)) :=
  fun k => X.integration hr A (diffTests r f k)

def slopeCost (f : TimeTest) : ℝ := ∫ t, ‖SchwartzMap.pderivCLM ℂ (1:ℝ) f t‖

theorem slopeCost_nonneg (f : TimeTest) : 0 ≤ slopeCost f :=
  integral_nonneg fun _ => norm_nonneg _

omit [CompleteSpace H] in
include hr in
theorem diffTest_bound (ha : ‖A‖ ≤ 1) (v : H) :
    r * ‖S.average r A (diffTest r f) v‖ ≤ slopeCost f * ‖v‖ := by
  have he : r * (∫ t, ‖diffTest r f t‖) = slopeCost f := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    change r * ‖(Complex.I / (r:ℂ)) • SchwartzMap.pderivCLM ℂ (1:ℝ) f t‖ = _
    rw [norm_smul,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hr.le,
      ← mul_assoc,mul_one_div_cancel hr.ne',one_mul]
  have hi := S.average_bound r A (diffTest r f)
  have hk := hi.trans (mul_le_of_le_one_right (by positivity) ha)
  refine (mul_le_mul_of_nonneg_left ((S.average r A _).le_of_opNorm_le hk v) hr.le).trans_eq ?_
  rw [← mul_assoc,he]

#print axioms XuGap.ContinuumSector.integration
#print axioms XuGap.ContinuumSector.chain
#print axioms XuGap.slopeCost_nonneg
#print axioms XuGap.diffTest_bound

end XuGap
