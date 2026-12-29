import XuGap.Sprint19WindowPrice

/-!
# A hard two-coordinate read that distinguishes identical singles

Unit diagonal, off-diagonal covariance plus or minus one half before
physical rescaling. Every single-coordinate integral agrees, whereas
the same-sign decision has different probabilities at every scale.
-/

noncomputable section
namespace XuGap.Sprint19.Correlation
open Matrix MeasureTheory Real
open scoped Matrix

abbrev V := Bool → ℝ

def matrix (d r : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun i j => if i = j then d else r

theorem symmetric (d r : ℝ) : (matrix d r)ᵀ = matrix d r := by
  ext i j
  simp only [matrix, Matrix.of_apply, transpose_apply, eq_comm]

theorem form (d r : ℝ) (x : V) :
    x ⬝ᵥ matrix d r *ᵥ x =
    d * (x false ^ 2 + x true ^ 2) + 2 * r * (x false * x true) := by
  simp [dotProduct, mulVec, matrix, Fintype.sum_bool]
  ring

theorem inverse (s : ℝ) (hs : s ^ 2 = 1) :
    matrix (4/3) (-2*s/3) * matrix 1 (s/2) = 1 := by
  ext i j
  cases i <;> cases j <;>
    norm_num [matrix, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool] <;>
    linarith only [hs]

def chart (s : ℝ) (hs : s ^ 2 = 1) : Chart Bool where
  C := matrix 1 (s/2)
  Q := matrix (4/3) (-2*s/3)
  m := 0
  symm := symmetric _ _
  qsymm := symmetric _ _
  left := inverse s hs
  right := by
    have h := congrArg Matrix.transpose (inverse s hs)
    rwa [transpose_mul, symmetric, symmetric, transpose_one] at h
  lower := by
    refine ⟨2 / 3, by norm_num, fun x => ?_⟩
    rw [form]
    simp only [dotProduct, Fintype.sum_bool]
    linarith only [sq_nonneg (x false - s * x true), congrArg (· * x true ^ 2) hs]

def plus := chart 1 (by norm_num)
def minus := chart (-1) (by norm_num)

def flip (i : Bool) (x : V) : V := fun j => if i = j then x j else - x j

theorem preserve (i : Bool) : MeasurePreserving (flip i) := by
  apply volume_preserving_pi (α' := fun _ : Bool => ℝ) (β' := fun _ => ℝ)
    (f := fun j t => if i = j then t else -t)
  intro j
  by_cases h : i = j
  · simpa only [if_pos h] using (MeasurePreserving.id (volume : Measure ℝ))
  · simpa only [if_neg h] using (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem embedding (i : Bool) : MeasurableEmbedding (flip i) := by
  have e : Function.Involutive (flip i) := by
    intro x
    funext j
    by_cases h : i = j <;> simp [flip, h]
  exact (show V ≃ᵐ V from ⟨⟨flip i, flip i, e, e⟩, (preserve i).measurable,
    (preserve i).measurable⟩).measurableEmbedding

theorem reflected_weight (a : ℝ) (i : Bool) (x : V) :
    plus.weight a (flip i x) = minus.weight a x := by
  simp only [Chart.weight, plus, minus, chart, sub_zero, form]
  cases i <;> simp [flip] <;> ring_nf <;> simp

theorem mass_eq (a : ℝ) : plus.mass a = minus.mass a := by
  unfold Chart.mass
  rw [← (preserve false).integral_comp (embedding false) (plus.weight a)]
  simp_rw [reflected_weight]

/-- Equality for all single-coordinate tests, in particular all bounded
Borel decisions. One must retain the actual joint marginal. -/
theorem same_single (a : ℝ) (i : Bool) (f : ℝ → ℝ) :
    (∫ x : V, plus.pdf a x * f (x i)) = ∫ x : V, minus.pdf a x * f (x i) := by
  rw [← (preserve i).integral_comp (embedding i) (fun x => plus.pdf a x * f (x i))]
  simp only [Chart.pdf, reflected_weight, mass_eq, show ∀ x : V, flip i x i = x i by
    intro x; simp [flip]]

def decision : Set V := {x | 0 < x false * x true}

theorem ordering {a : ℝ} (ha : 0 < a) (x : V) :
    minus.pdf a x < plus.pdf a x ↔ x ∈ decision := by
  rw [Chart.pdf, Chart.pdf, mass_eq, div_lt_div_iff_of_pos_right (minus.mass_pos ha)]
  simp only [Chart.weight, plus, minus, chart, sub_zero, form, exp_lt_exp,
    decision, Set.mem_setOf_eq]
  rw [neg_mul, neg_mul (a / 2), neg_lt_neg_iff, mul_lt_mul_iff_of_pos_left (by positivity : 0 < a / 2)]
  constructor <;> intro h <;> linarith only [h]

theorem joint_differs {a : ℝ} (ha : 0 < a) :
    (∫ x, decision.indicator (minus.pdf a) x) < ∫ x, decision.indicator (plus.pdf a) x := by
  have hd : MeasurableSet decision :=
    measurableSet_lt measurable_const ((measurable_pi_apply false).mul (measurable_pi_apply true))
  have hp := (plus.pdf_integrable ha).indicator hd
  have hm := (minus.pdf_integrable ha).indicator hd
  let f (x : V) := max (plus.pdf a x - minus.pdf a x) 0
  have e : (fun x => decision.indicator (plus.pdf a) x - decision.indicator (minus.pdf a) x)
      = f := by
    funext x
    unfold f
    by_cases h : x ∈ decision
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, max_eq_left]
      exact sub_nonneg.mpr ((ordering ha x).mpr h).le
    · rw [Set.indicator_of_not_mem h, Set.indicator_of_not_mem h, sub_zero, max_eq_right]
      exact sub_nonpos.mpr (le_of_not_gt (mt (ordering ha x).mp h))
  have hi : Integrable f := e ▸ (show Integrable (fun x => decision.indicator (plus.pdf a) x -
    decision.indicator (minus.pdf a) x) from hp.sub hm)
  rw [← sub_pos, ← integral_sub hp hm, e]
  apply integral_pos_of_integrable_nonneg_nonzero (x := fun _ => 1)
    (((plus.continuous_pdf a).sub (minus.continuous_pdf a)).max continuous_const)
    hi (fun _ => le_max_right _ _)
  exact (lt_max_of_lt_left (sub_pos.mpr ((ordering ha _).mpr (by norm_num [decision])))).ne'

end XuGap.Sprint19.Correlation

#print axioms XuGap.Sprint19.Correlation.symmetric
#print axioms XuGap.Sprint19.Correlation.form
#print axioms XuGap.Sprint19.Correlation.inverse
#print axioms XuGap.Sprint19.Correlation.chart
#print axioms XuGap.Sprint19.Correlation.preserve
#print axioms XuGap.Sprint19.Correlation.embedding
#print axioms XuGap.Sprint19.Correlation.reflected_weight
#print axioms XuGap.Sprint19.Correlation.mass_eq
#print axioms XuGap.Sprint19.Correlation.same_single
#print axioms XuGap.Sprint19.Correlation.ordering
#print axioms XuGap.Sprint19.Correlation.joint_differs
