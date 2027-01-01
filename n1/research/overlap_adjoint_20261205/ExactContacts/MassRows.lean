import ExactContacts.RowDifference
import ExactContacts.MassOrder

/-!
# Every deformed row and every complementary row stays in the unit ball
-/

noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder ComplexConjugate
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℂ}

variable (w : Balanced D)
include w

theorem Balanced.adjoint : Balanced Dᴴ := by
  have t : ((1-D)-D)ᴴ * ((1-D)-D) = 1 := by
    have u := w.square
    change Dᴴ * (1-D) + (1-D)ᴴ * D = 0 at w
    rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub _ (1-D) D,Matrix.mul_sub Dᴴ (1-D) D]
    linear_combination (norm:=abel) -u - w
  have h := Matrix.mul_eq_one_comm.mp t
  change (Dᴴ)ᴴ * (1-Dᴴ) + (1-Dᴴ)ᴴ * Dᴴ = 0
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_sub,Matrix.conjTranspose_one] at h
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_sub,Matrix.sub_mul,mul_one,one_mul] at h ⊢
  ext i j
  have f := congrFun (congrFun h i) j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.zero_apply] at f ⊢
  linear_combination -f / 2

theorem Balanced.rows (i : I) :
    RowCap (D i) ∧ RowCap ((1-D : Matrix I I ℂ) i) := by
  have u := w.adjoint.square
  rw [Matrix.conjTranspose_conjTranspose,← Matrix.conjTranspose_one,← Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose] at u
  have h := congrFun (congrFun u i) i
  rw [Matrix.conjTranspose_one,Matrix.sub_apply,Matrix.one_apply_eq,row_metric,row_metric] at h
  have z := congrArg Complex.re h
  rw [Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.ofReal_re] at z
  unfold RowCap
  constructor
  · apply sub_nonneg.mp
    rw [z]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [←z]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end ExactContacts.Marked
