import XuGap.KernelFill

/-!
# Normality and exact grade symmetry of the overlap energy
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

theorem chargedOverlap.conjugate (h : chargedOverlap D) :
    spinGrade n * D * spinGrade n = star D := by
  rw [← h.grade,mul_assoc,spinGrade_square,mul_one]

theorem chargedOverlap.grade_adjoint (h : chargedOverlap D) :
    spinGrade n * star D = D * spinGrade n := by
  rw [← h.conjugate, ← mul_assoc,← mul_assoc,spinGrade_square,one_mul]

theorem chargedOverlap.normal (h : chargedOverlap D) : D * star D = star D * D := by
  have he := congrArg (fun A => A * spinGrade n) h.gw
  change (D * spinGrade n + spinGrade n * D) * spinGrade n =
    ((2:ℝ) • (D * spinGrade n * D)) * spinGrade n at he
  rw [add_mul, mul_assoc D, spinGrade_square, mul_one,h.conjugate,
    Algebra.smul_mul_assoc,mul_assoc D, mul_assoc D,h.conjugate,add_comm,h.circle] at he
  exact (smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)) he.symm

theorem chargedOverlap.square_grade (h : chargedOverlap D) :
    star D * D * spinGrade n = spinGrade n * (star D * D) := by
  rw [mul_assoc,← h.grade_adjoint,← mul_assoc,h.grade,mul_assoc,h.normal]

theorem grade_unit (n : ℕ) [NeZero n] : spinGrade n ∈ unitary _ := by
  rw [unitary.mem_iff,spinGrade_star,spinGrade_square]
  exact ⟨rfl,rfl⟩

theorem chargedOverlap.adjoint_norm (h : chargedOverlap D) (v : SpinSpace (FullSlot n)) :
    ‖opB (star D) v‖ = ‖opB D v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← realForm_square, ← realForm_square, star_star, h.normal]

theorem chargedOverlap.grade_norm (h : chargedOverlap D) (v : SpinSpace (FullSlot n)) :
    ‖opB D (opB (spinGrade n) v)‖ = ‖opB D v‖ := by
  rw [← ContinuousLinearMap.mul_apply,← map_mul,← h.grade_adjoint,map_mul,
    ContinuousLinearMap.mul_apply,spin_unitary_isometry (grade_unit n),h.adjoint_norm]

theorem chargedOverlap.square_norm (h : chargedOverlap D) (v : SpinSpace (FullSlot n)) :
    ‖opB (star D * D) v‖ = ‖opB D (opB D v)‖ := by
  rw [map_mul,ContinuousLinearMap.mul_apply,h.adjoint_norm]

theorem square_bound (D : CBlock (FullSlot n)) (v : SpinSpace (FullSlot n)) :
    ‖opB D v‖^2 ≤ ‖v‖ * ‖opB (star D * D) v‖ := by
  rw [← realForm_square,realForm]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

end XuGap

#print axioms XuGap.chargedOverlap.conjugate
#print axioms XuGap.chargedOverlap.grade_adjoint
#print axioms XuGap.chargedOverlap.normal
#print axioms XuGap.chargedOverlap.square_grade
#print axioms XuGap.grade_unit
#print axioms XuGap.chargedOverlap.adjoint_norm
#print axioms XuGap.chargedOverlap.grade_norm
#print axioms XuGap.chargedOverlap.square_norm
#print axioms XuGap.square_bound
