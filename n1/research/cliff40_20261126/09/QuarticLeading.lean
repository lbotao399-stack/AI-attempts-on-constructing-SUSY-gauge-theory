import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel

/- Pure coefficientwise two-grade extraction and covariance algebra.  The
potential weights and the same physical normalized law are supplied separately
by the analytic chart arguments.  The coefficients in the covariance
identities live in a COMMUTATIVE ring: e.g. the even part of a Grassmann
algebra, not an arbitrary product of odd generators. -/
namespace QuarticLeading
open scoped BigOperators

/-- Grade extraction for a finite nonnegative array: all selected monomials
must pay the specified common factor.  This does not compare coefficients
of two numerically ordered signed functions. -/
theorem grade_extract (S T : Finset (ℕ × ℕ)) (hTS : T ⊆ S)
    (a : ℕ × ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (R₁ R₂ D C : ℝ) (hr₁ : 0 ≤ R₁) (hr₂ : 0 ≤ R₂)
    (hd : 0 < D)
    (hcost : ∀ n ∈ T, D ≤ R₁^n.1 * R₂^n.2)
    (hbudget : (∑ n ∈ S, a n * (R₁^n.1 * R₂^n.2)) ≤ C) :
    (∑ n ∈ T, a n) ≤ C / D := by
  apply (le_div_iff₀ hd).2
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ n ∈ T, a n * (R₁^n.1 * R₂^n.2) := by
      exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hcost n hn) (ha n)
    _ ≤ ∑ n ∈ S, a n * (R₁^n.1 * R₂^n.2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hTS
      intro n _ _
      exact mul_nonneg (ha n) (mul_nonneg (pow_nonneg hr₁ _) (pow_nonneg hr₂ _))
    _ ≤ C := hbudget

/-- For retained quartic degree two, remove the (2,0) part, keeping
exactly the mixed (1,1) and remainder square (0,2) contributions. -/
theorem mixed_quartic_extract (S : Finset (ℕ × ℕ))
    (h11 : (1,1) ∈ S) (h02 : (0,2) ∈ S)
    (a : ℕ × ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (R₁ R₂ C : ℝ) (hr : 1 ≤ R₁) (horder : R₁ ≤ R₂)
    (hbudget : (∑ n ∈ S, a n * (R₁^n.1 * R₂^n.2)) ≤ C) :
    a (1,1) + a (0,2) ≤ C/(R₁*R₂) := by
  have hr₁ : 0 < R₁ := lt_of_lt_of_le zero_lt_one hr
  have hr₂ : 0 < R₂ := lt_of_lt_of_le hr₁ horder
  let T : Finset (ℕ × ℕ) := {(1,1),(0,2)}
  have hTS : T ⊆ S := by
    intro n hn
    simp [T] at hn
    rcases hn with rfl | rfl
    · exact h11
    · exact h02
  have hc : ∀ n ∈ T, R₁*R₂ ≤ R₁^n.1 * R₂^n.2 := by
    intro n hn
    simp [T] at hn
    rcases hn with rfl | rfl
    · simp
    · simpa [pow_two] using mul_le_mul_of_nonneg_right horder hr₂.le
  have h := grade_extract S T hTS a ha R₁ R₂ (R₁*R₂) C
      hr₁.le hr₂.le (mul_pos hr₁ hr₂) hc hbudget
  simpa [T] using h

/-- Twice the degree-four connected log coefficient: for even (commuting)
marks H,J and one shared normalized linear moment functional, the raw
second moment of H+J is hh+2hj+jj and its mean is h+j. -/
theorem quartic_covariance_split {A : Type*} [CommRing A]
    (h j hh hj jj : A) :
    (hh+2*hj+jj) - (h+j)^2 =
      (hh-h^2) + 2*(hj-h*j) + (jj-j^2) := by
  ring

/-- Subtracting the leading H-H covariance leaves the mixed and J-J terms. -/
theorem quartic_covariance_remainder {A : Type*} [CommRing A]
    (h j hh hj jj : A) :
    (hh+2*hj+jj) - (h+j)^2 - (hh-h^2) =
      2*(hj-h*j) + (jj-j^2) := by
  ring

/-- The deterministic reference drops out of second connected moments
before the common projection, by normalization of the same law. -/
theorem deterministic_shift_variance {A : Type*} [CommRing A]
    (d h hh : A) :
    (d^2+2*d*h+hh) - (d+h)^2 = hh-h^2 := by ring

section OrthogonalDefect
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonality is ordinary transpose, not conjugate transpose.  This
identity holds algebraically on the complex orthogonal group. -/
theorem orthogonal_defect_sum (O : Matrix ι ι ℂ) (hO : O * Oᵀ = 1) :
    (O-1) + (O-1)ᵀ = -((O-1)*(O-1)ᵀ) := by
  simp only [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, mul_sub,
    mul_one, one_mul, hO]
  abel

/-- The symmetric defect of a rotation is *exactly* quadratic in O-I. -/
theorem orthogonal_defect_symmetric (O : Matrix ι ι ℂ) (hO : O * Oᵀ = 1) :
    (1/2 : ℂ) • ((O-1) + (O-1)ᵀ) =
      -((1/2 : ℂ) • ((O-1)*(O-1)ᵀ)) := by
  rw [orthogonal_defect_sum O hO, smul_neg]

noncomputable def tangentPart (D : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1/2 : ℂ) • (D-Dᵀ)

noncomputable def symmetricPart (D : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1/2 : ℂ) • (D+Dᵀ)

omit [Fintype ι] [DecidableEq ι] in
theorem tangentPart_transpose (D : Matrix ι ι ℂ) :
    (tangentPart D)ᵀ = -tangentPart D := by
  unfold tangentPart
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
    ← smul_neg, neg_sub]

omit [Fintype ι] [DecidableEq ι] in
theorem symmetricPart_transpose (D : Matrix ι ι ℂ) :
    (symmetricPart D)ᵀ = symmetricPart D := by
  unfold symmetricPart
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
    add_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem tangent_symmetric_decomposition (D : Matrix ι ι ℂ) :
    D = tangentPart D + symmetricPart D := by
  ext i j
  simp only [tangentPart, symmetricPart, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- In a root-fixed oriented orthogonal link defect, the reverse list
has the NEGATED tangent and the SAME symmetric quadratic correction. -/
theorem reverse_oriented_defect (D : Matrix ι ι ℂ) :
    Dᵀ = -tangentPart D + symmetricPart D := by
  calc
    Dᵀ = (tangentPart D + symmetricPart D)ᵀ :=
      congrArg Matrix.transpose (tangent_symmetric_decomposition D)
    _ = _ := by
      rw [Matrix.transpose_add, tangentPart_transpose, symmetricPart_transpose]

theorem forward_relative_defect (O X : Matrix ι ι ℂ) :
    O*X-X = tangentPart (O-1)*X + symmetricPart (O-1)*X := by
  calc
    O*X-X = (O-1)*X := by rw [sub_mul, one_mul]
    _ = _ := by rw [← add_mul, ← tangent_symmetric_decomposition]

/-- Reverse orientation of a left-relative rotation is right-relative:
the fixed replica must multiply the reverse defect from the LEFT. -/
theorem reverse_relative_defect (O X : Matrix ι ι ℂ) :
    (O*X)ᵀ-Xᵀ =
      Xᵀ * (-tangentPart (O-1)) + Xᵀ * symmetricPart (O-1) := by
  calc
    (O*X)ᵀ-Xᵀ = Xᵀ * (O-1)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, mul_sub, mul_one]
    _ = _ := by rw [reverse_oriented_defect (O-1), mul_add]

#print axioms forward_relative_defect
#print axioms reverse_relative_defect

#print axioms orthogonal_defect_sum
#print axioms orthogonal_defect_symmetric
#print axioms tangentPart_transpose
#print axioms symmetricPart_transpose
#print axioms tangent_symmetric_decomposition
#print axioms reverse_oriented_defect
end OrthogonalDefect

#print axioms grade_extract
#print axioms mixed_quartic_extract
#print axioms quartic_covariance_split
#print axioms quartic_covariance_remainder
#print axioms deterministic_shift_variance
end QuarticLeading
