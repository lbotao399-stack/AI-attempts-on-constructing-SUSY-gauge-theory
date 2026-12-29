import XuGap.Sprint19WindowPrice

/-!
# A one-column test of the physical scale

A literal one-row window with an offset of size 1 / sqrt(y) has a
nonvanishing joint L1 discrepancy at inverse coupling y. This tests the
Gaussian comparison formula, without asserting a Wilson realization.
-/

noncomputable section
namespace XuGap.Sprint19.Scale
open Matrix MeasureTheory Real

def window : Windows Unit Unit where
  loc := Function.Embedding.refl _
  active := Finset.univ
  patch := fun _ => Finset.univ
  center := by simp
  live := by simp

def rows (d : ℝ) : Rows Unit Unit where
  L := fun _ _ => 1
  f := fun _ => -d

theorem gram_one (d : ℝ) (i : Unit) : window.gram (rows d) i = 1 := by
  ext x y
  have h : x = y := Subtype.ext (Subsingleton.elim _ _)
  subst y
  simp [Windows.gram, Windows.coeff, window, rows]

theorem one_inverse {I : Type*} [Fintype I] [DecidableEq I] :
    (1 : Matrix I I ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (by rw [one_mul])

theorem column (d : ℝ) (i : Unit) (x : window.patch i) : window.col (rows d) i x = 1 := by
  rw [Windows.col, gram_one, one_inverse, Matrix.one_apply,
    if_pos (show x = window.origin i from Subtype.ext (Subsingleton.elim _ _))]

theorem covariance (d : ℝ) : window.cov (rows d) = 1 := by
  ext i j
  have e (k l : Unit) : window.entry (rows d) k (window.loc l) = 1 := by
    rw [Windows.entry, dif_pos (show window.loc l ∈ window.patch k by simp [window]), column]
  rw [Windows.cov, Matrix.of_apply, e, Matrix.one_apply, if_pos (Subsingleton.elim i j)]
  norm_num

theorem center (d : ℝ) : window.mean (rows d) = fun _ => d := by
  funext i
  rw [Windows.mean, Finset.sum_eq_single (window.origin i)]
  · rw [column, one_mul]
    simp [Windows.source, Windows.coeff, window, rows]
  · intro x _ hx
    exact (hx (Subtype.ext (Subsingleton.elim _ _))).elim
  · simp

def normal (d : ℝ) : Chart Unit where
  C := 1
  Q := 1
  m := fun _ => d
  symm := transpose_one
  qsymm := transpose_one
  left := one_mul _
  right := one_mul _
  lower := ⟨1, by norm_num, fun v => by simp⟩

theorem realized (d : ℝ) : (normal d).C = window.cov (rows d) ∧
    (normal d).m = window.mean (rows d) := ⟨(covariance d).symm, (center d).symm⟩

theorem weight_eval (y d : ℝ) (x : Unit → ℝ) :
    (normal d).weight y x = exp (-(y / 2) * (x () - d) ^ 2) := by
  simp [Chart.weight, normal, dotProduct, sq]

theorem same_mass (y d : ℝ) : (normal d).mass y = (normal 0).mass y := by
  have h : (normal d).weight y = fun x => (normal 0).weight y (x - fun _ => d) := by
    funext x
    simp only [weight_eval, Pi.sub_apply, sub_zero]
  unfold Chart.mass
  rw [h, integral_sub_right_eq_self]

theorem reflection (y : ℝ) (x : Unit → ℝ) : (normal 0).pdf y (-x) = (normal 0).pdf y x := by
  simp [Chart.pdf, weight_eval]

theorem half_line {y : ℝ} (hy : 0 < y) (x : Unit → ℝ) (hx : x () ≤ 0) :
    (normal (1 / √y)).pdf y x ≤ exp (-(1 / 2)) * (normal 0).pdf y x := by
  unfold Chart.pdf
  rw [same_mass y (1 / √y), weight_eval, weight_eval, ← mul_div_assoc, ← exp_add, sub_zero]
  apply div_le_div_of_nonneg_right _ ((normal 0).mass_pos hy).le
  apply Real.exp_le_exp.mpr
  have he : y * (1 / √y) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt hy.le, mul_one_div, div_self hy.ne']
  linarith only [he, mul_nonpos_of_nonpos_of_nonneg hx
    (show 0 ≤ y * (1 / √y) by positivity)]

/-- On at least one member of each reflected pair the likelihood ratio
is at most exp(-1/2). The lower bound is independent of y. -/
theorem nonvanishing {y : ℝ} (hy : 0 < y) :
    (1 - exp (-(1 / 2))) / 2 ≤
      ∫ x, |(normal 0).pdf y x - (normal (1 / √y)).pdf y x| := by
  let D (x : Unit → ℝ) := |(normal 0).pdf y x - (normal (1 / √y)).pdf y x|
  have hd : Integrable D :=
    (((normal 0).pdf_integrable hy).sub ((normal (1 / √y)).pdf_integrable hy)).abs
  have h (x : Unit → ℝ) (hx : x () ≤ 0) :
      (1 - exp (-(1 / 2))) * (normal 0).pdf y x ≤ D x := by
    unfold D
    refine le_trans ?_ (le_abs_self _)
    linarith only [half_line hy x hx]
  have hi : Integrable (fun x => D (-x)) := hd.comp_neg
  have e := integral_mono (((normal 0).pdf_integrable hy).const_mul (1 - exp (-(1 / 2))))
    (hd.add hi) (fun x => by
      change _ ≤ D x + D (-x)
      rcases le_total (x ()) 0 with hx | hx
      · exact (h x hx).trans (le_add_of_nonneg_right (abs_nonneg _))
      · have he := h (-x) (by simpa using hx)
        rw [reflection] at he
        exact he.trans (le_add_of_nonneg_left (abs_nonneg _)))
  simp only [Pi.add_apply] at e
  rw [integral_const_mul, (normal 0).pdf_normalized hy, integral_add hd hi,
    integral_neg_eq_self] at e
  change _ ≤ ∫ x, D x
  linarith only [e]

end XuGap.Sprint19.Scale

#print axioms XuGap.Sprint19.Scale.gram_one
#print axioms XuGap.Sprint19.Scale.one_inverse
#print axioms XuGap.Sprint19.Scale.column
#print axioms XuGap.Sprint19.Scale.covariance
#print axioms XuGap.Sprint19.Scale.center
#print axioms XuGap.Sprint19.Scale.realized
#print axioms XuGap.Sprint19.Scale.weight_eval
#print axioms XuGap.Sprint19.Scale.same_mass
#print axioms XuGap.Sprint19.Scale.reflection
#print axioms XuGap.Sprint19.Scale.half_line
#print axioms XuGap.Sprint19.Scale.nonvanishing
