import ExactContacts.OrthogonalKernel

/-!
# Splitting off the exact zero-mode factor

The mixed product identity implies that the kernel is reducing.
The complementary determinant remains nonzero at zero mass.
-/

noncomputable section
open Filter Topology Matrix Module
open scoped ComplexConjugate
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℂ}

omit [DecidableEq I] in
theorem projection_sq (D : Matrix I I ℂ) :
    zeroProjection D * zeroProjection D = zeroProjection D := by
  rw [zeroProjection,Matrix.mul_assoc,← Matrix.mul_assoc (dual D),dual_frame,Matrix.one_mul]

omit [DecidableEq I] in
theorem projection_fixes {x : I → ℂ} (h : D *ᵥ x = 0) :
    zeroProjection D *ᵥ x = x := by
  obtain ⟨y,rfl⟩ := (frame_spans _).mp h
  rw [zeroProjection,mulVec_mulVec,Matrix.mul_assoc,dual_frame,Matrix.mul_one]

theorem kills (D : Matrix I I ℂ) : D * zeroProjection D = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.zero_mulVec,← mulVec_mulVec]
  apply (frame_spans _).mpr
  exact ⟨_,mulVec_mulVec _ _ _⟩

omit [DecidableEq I] in
theorem projection_trace (D : Matrix I I ℂ) :
    (zeroProjection D).trace = nullity D := by
  rw [zeroProjection,Matrix.trace_mul_comm,dual_frame,Matrix.trace_one,Fintype.card_fin]

theorem projection_det (D : Matrix I I ℂ) (c : ℂ) :
    (1 + (c-1) • zeroProjection D).det = c ^ nullity D := by
  rw [zeroProjection,← Matrix.smul_mul,Matrix.det_one_add_mul_comm,
    Matrix.mul_smul,dual_frame,sub_smul,one_smul,add_sub_cancel,
    Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one]

variable (w : star D * (1-D) + star (1-D) * D = 0)
include w

theorem kills_left : zeroProjection D * D = 0 := by
  have t := congrArg (· * zeroProjection D) w
  simp only [Matrix.add_mul,Matrix.mul_assoc,Matrix.sub_mul,one_mul,kills,
    sub_zero,mul_zero,add_zero,zero_mul] at t
  have v := congrArg Matrix.conjTranspose t
  rw [Matrix.conjTranspose_mul,projection_star,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] at v
  exact v

theorem deflated_unit : IsUnit (D + zeroProjection D) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Ne,← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨x,h,e⟩
  have a := congrArg (zeroProjection D *ᵥ ·) e
  dsimp only at a
  rw [mulVec_mulVec,Matrix.mul_add,kills_left w,projection_sq,zero_add,mulVec_zero] at a
  rw [Matrix.add_mulVec,a,add_zero] at e
  exact h ((projection_fixes e).symm.trans a)

end ExactContacts.Marked
