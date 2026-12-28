import XuGap.ActualEnergyTranslationGenerator
import XuGap.AverageOperator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H)
theorem actualEnergy_axis_origin (v : S.resolution.smooth) :
    HasDerivAt (fun t : ℝ => S.move (t • axis 0) v)
      (Complex.I • (actualEnergyGenerator S v:H)) 0 := actualEnergyTranslationDerivative S v

theorem actualEnergy_move_slope (v : S.resolution.smooth) (t : ℝ) :
    HasDerivAt (fun s : ℝ => S.move (s • axis 0) v)
      (Complex.I • S.move (t • axis 0) (actualEnergyGenerator S v)) t := by
  have h := ((S.move (t • axis 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (actualEnergy_axis_origin S v)
  simp only [ContinuousLinearMap.coe_restrictScalars',map_smul] at h
  have h' := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h :
    HasDerivAt (fun a : ℝ => S.move (t • axis 0) (S.move (a • axis 0) v))
      (Complex.I • S.move (t • axis 0) (actualEnergyGenerator S v)) (t-t))
  refine h'.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
  change S.move (a • axis 0) v = S.move (t • axis 0) (S.move ((a-t) • axis 0) v)
  rw [← ContinuousLinearMap.mul_apply,← S.move_add,← add_smul,show t+(a-t) = a by ring]


theorem actualEnergy_back_slope (v : S.resolution.smooth) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => S.move (-((s*r) • axis 0)) v)
      ((-↑r * Complex.I) • S.move (-((t*r) • axis 0)) (actualEnergyGenerator S v)) t := by
  have h := (actualEnergy_move_slope S v (-(t*r))).scomp t (((hasDerivAt_id' t).mul_const r).neg)
  simp only [Function.comp_def,one_mul,neg_smul,← Complex.coe_smul,Complex.ofReal_neg,
    smul_smul] at h
  rw [neg_mul,neg_smul]
  exact h

theorem actualEnergy_weak_slope (A : H →L[ℂ] H)
    (u v : S.resolution.smooth) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪(u:H),S.transport ((s*r) • axis 0) A v⟫_ℂ)
      ((↑r * Complex.I) * (⟪(actualEnergyGenerator S u : H),S.transport ((t*r) • axis 0) A v⟫_ℂ -
        ⟪(u:H),S.transport ((t*r) • axis 0) A (actualEnergyGenerator S v)⟫_ℂ)) t := by
  have h := (actualEnergy_back_slope S u r t).inner ℂ
    ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (actualEnergy_back_slope S v r t))
  simp only [S.transport_inner]
  simp only [ContinuousLinearMap.coe_restrictScalars',Function.comp_def,map_smul,
    inner_smul_left,inner_smul_right,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I] at h
  convert h using 1
  ring



def actualDiffTest (r : ℝ) (f : TimeTest) : TimeTest :=
  (Complex.I / (r : ℂ)) • SchwartzMap.pderivCLM ℂ (1 : ℝ) f

def actualDiffTests (r : ℝ) (f : TimeTest) : ℕ → TimeTest
  | 0 => f
  | n+1 => actualDiffTest r (actualDiffTests r f n)

variable {r : ℝ} (hr : 0 < r) (A : H →L[ℂ] H) (f : TimeTest)
include hr in
theorem actualEnergy_integration (u v : S.resolution.smooth) :
    ⟪(actualEnergyGenerator S u:H), S.average r A f v⟫_ℂ =
      ⟪(u:H),S.average r A f (actualEnergyGenerator S v) + S.average r A (actualDiffTest r f) v⟫_ℂ := by
  let d := SchwartzMap.pderivCLM ℂ (1 : ℝ) f
  let F (t : ℝ) := ⟪(u:H),S.timeOrbit r A t v⟫_ℂ
  let a (t : ℝ) := ⟪(actualEnergyGenerator S u:H),S.timeOrbit r A t v⟫_ℂ
  let b (t : ℝ) := ⟪(u:H),S.timeOrbit r A t (actualEnergyGenerator S v)⟫_ℂ
  have hf (t : ℝ) : HasDerivAt (⇑f) (d t) t := f.differentiableAt.hasDerivAt
  have ht (t : ℝ) : HasDerivAt F (↑r * Complex.I * (a t - b t)) t :=
    actualEnergy_weak_slope S A u v r t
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


#print axioms XuGap.actualEnergy_axis_origin
#print axioms XuGap.actualEnergy_move_slope
#print axioms XuGap.actualEnergy_back_slope
#print axioms XuGap.actualEnergy_weak_slope
#print axioms XuGap.actualEnergy_integration
end XuGap
