import XuGap.WardGramSpectrum
import XuGap.ActualU1PolaritySpectralU01
import Mathlib.Data.Matrix.Rank

/-!
# Null spaces counted without lifting the zero singular values
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder
open XuGap.WardGram XuGap.ActualU1PolaritySpectralU01
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (A : Matrix I I ℂ)

def missing := Fintype.card I - A.rank

def excluded (i : I) : ℝ := if levels A i = 0 then 1 else 0

def nullSpace := spec (frame A) (excluded A)

def partialSolve := spec (frame A) (fun i => (levels A i)⁻¹)

omit [Nonempty I] [DecidableEq I] in
theorem missing_rank {B : Matrix I I ℂ} (h : A.rank = B.rank) : missing A = missing B := by
  rw [missing,missing,h]

omit [Nonempty I] in
theorem missing_count :
    missing A = (Finset.univ.filter fun i => levels A i = 0).card := by
  have hr : A.rank = Fintype.card {i // levels A i ≠ 0} :=
    (Matrix.rank_conjTranspose_mul_self A).symm.trans
      (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian.rank_eq_card_non_zero_eigs
  rw [missing,hr,← Fintype.card_subtype_compl (fun i => levels A i ≠ 0),
    Fintype.card_subtype]
  simp only [ne_eq,not_not]

omit [Nonempty I] in
theorem self_spec (v : I → ℝ) :
    (spec (frame A) v)ᴴ = spec (frame A) v := by
  change (frame A * Matrix.diagonal (fun i => (v i:ℂ)) * (frame A)ᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose,← Matrix.mul_assoc]
  have he : star (fun i => (v i:ℂ)) = (fun i => (v i:ℂ)) := by
    funext i
    simp
  rw [he]
  rfl

omit [Nonempty I] in
theorem null_star : (nullSpace A)ᴴ = nullSpace A := self_spec A _

theorem null_square : nullSpace A * nullSpace A = nullSpace A := by
  rw [nullSpace,spec_mul _ (frame_unit A)]
  apply congrArg (spec (frame A))
  funext i
  by_cases h : levels A i = 0 <;> simp [excluded,h]

theorem null_right : A * nullSpace A = 0 := by
  apply (Matrix.conjTranspose_mul_self_mul_eq_zero A _).mp
  change Aᴴ * A * spec (frame A) (excluded A) = _
  rw [show Aᴴ * A = spec (frame A) (levels A) from spectral A,
    spec_mul _ (frame_unit A)]
  have he : levels A * excluded A = 0 := by
    ext i
    by_cases h : levels A i = 0 <;> simp [excluded,h]
  rw [he]
  simp [spec]

theorem partial_right : partialSolve A * (Aᴴ * A) = 1 - nullSpace A := by
  rw [partialSolve,show Aᴴ * A = spec (frame A) (levels A) from spectral A,
    spec_mul _ (frame_unit A),nullSpace,← spec_one (frame A) (frame_onto A),← spec_sub]
  apply congrArg (spec (frame A))
  funext i
  by_cases h : levels A i = 0 <;> simp [excluded,h]

#print axioms XuGap.WardDefect.missing
#print axioms XuGap.WardDefect.excluded
#print axioms XuGap.WardDefect.nullSpace
#print axioms XuGap.WardDefect.partialSolve
#print axioms XuGap.WardDefect.missing_rank
#print axioms XuGap.WardDefect.missing_count
#print axioms XuGap.WardDefect.self_spec
#print axioms XuGap.WardDefect.null_star
#print axioms XuGap.WardDefect.null_square
#print axioms XuGap.WardDefect.null_right
#print axioms XuGap.WardDefect.partial_right

end XuGap.WardDefect
