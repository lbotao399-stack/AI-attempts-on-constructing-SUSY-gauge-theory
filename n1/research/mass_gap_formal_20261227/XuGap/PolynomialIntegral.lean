import XuGap.PolynomialOrbit

/-!
# Actual translated polynomial vectors on one energy interval
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : CoreField S.resolution.smooth)
variable (e : GapScale) {m : ℕ} {C : ℝ}

def CoreField.intervalVector (j : ℕ) (v : H) (t : ℝ) : H :=
  ((A.atTime e t).act (S.sliceInput e j v) : H)

theorem CoreField.interval_value (j : ℕ) (v : H) (t : ℝ) :
    A.intervalVector e j v t =
      S.transport (scaledPosition e t 0) (A.inputOp ((1+(j:ℝ))*e))
        ((S.rescale e).resolution.band j v) := by
  rw [S.transport_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    A.input_value,S.cut_move_band _ _ _ _ le_rfl]
  rfl

theorem CoreField.interval_continuous (j : ℕ) (v : H) :
    Continuous (A.intervalVector e j v) := by
  simp_rw [funext (A.interval_value e j v)]
  exact (S.transport_cont _ _).comp
    (continuous_const.smul (jointVector.continuous.comp
      (continuous_id.prodMk continuous_const)))

theorem CoreField.interval_bound (j : ℕ) (v : H) (t : ℝ) :
    ‖A.intervalVector e j v t‖ ≤ ‖A.inputOp ((1+(j:ℝ))*e)‖ * ‖v‖ := by
  rw [A.interval_value]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (S.transport_bound _ _)
    (((S.rescale e).resolution.band j).le_of_opNorm_le
      ((S.rescale e).resolution.contract _) _ |>.trans_eq (one_mul _))
    (norm_nonneg _) (norm_nonneg _))

def CoreField.intervalMean (j : ℕ) (v : H) (f : TimeTest) :=
  ∫ t, f t • A.intervalVector e j v t

def CoreField.intervalBack (j : ℕ) (v : H) (f : TimeTest) :=
  ∫ t, conj (f t) • A.reverse.intervalVector e j v t

theorem CoreField.interval_integrable (j : ℕ) (v : H) (f : TimeTest) :
    Integrable (fun t => f t • A.intervalVector e j v t) :=
  smear_integrable volume f (A.interval_continuous e j v) (A.interval_bound e j v)

theorem CoreField.interval_conjugate (j : ℕ) (v : H) (f : TimeTest) :
    Integrable (fun t => conj (f t) • A.reverse.intervalVector e j v t) := by
  refine (A.reverse.interval_integrable e j v f).norm.mono'
    ((Complex.continuous_conj.comp f.continuous).smul
      (A.reverse.interval_continuous e j v)).aestronglyMeasurable ?_
  filter_upwards with t
  simp [norm_smul]

#print axioms XuGap.CoreField.interval_value
#print axioms XuGap.CoreField.interval_continuous
#print axioms XuGap.CoreField.interval_bound
#print axioms XuGap.CoreField.interval_integrable
#print axioms XuGap.CoreField.interval_conjugate

end XuGap
