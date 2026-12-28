import XuGap.VacuumGram

/-!
# Trace and two mutually orthogonal complex lines in a kernel
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open Matrix
open scoped ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}

theorem kernel_trace_nonneg (h : A.PosSemidef) : 0 ≤ A.trace := by
  classical
  apply Finset.sum_nonneg
  intro i _
  simpa only [mulVec_single_one,← Pi.single_star,star_one,single_dotProduct,one_mul,
    transpose_apply,diag_apply] using h.2 (Pi.single i 1)

theorem kernel_trace_mul_nonneg (h : A.PosSemidef) (k : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨C,rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp k
  have e := kernel_trace_nonneg (h.mul_mul_conjTranspose_same C)
  rwa [trace_mul_cycle,trace_mul_comm] at e

def kernelLine (x : ι → ℂ) : Matrix ι ι ℂ := vecMulVec x (star x)

omit [Fintype ι] in
theorem kernelLine_dagger (x : ι → ℂ) : (kernelLine x)ᴴ = kernelLine x := by
  ext i j
  simp only [conjTranspose_apply,kernelLine,vecMulVec_apply,Pi.star_apply,StarMul.star_mul,star_star]

theorem kernelLine_product (x y : ι → ℂ) :
    kernelLine x * kernelLine y = (star x ⬝ᵥ y) • vecMulVec x (star y) := by
  ext i j
  simp only [kernelLine,mul_apply,vecMulVec_apply,smul_apply,smul_eq_mul,
    dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem kernelLine_read (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    (A * kernelLine x).trace = star x ⬝ᵥ A *ᵥ x := by
  simp only [trace,diag_apply,kernelLine,mul_apply,vecMulVec_apply,mulVec,
    dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable [DecidableEq ι]

def otherLines (x y : ι → ℂ) : Matrix ι ι ℂ :=
  (star x ⬝ᵥ x) • (1 : Matrix ι ι ℂ) - (kernelLine x + kernelLine y)

theorem otherLines_dagger (x y : ι → ℂ) : (otherLines x y)ᴴ = otherLines x y := by
  simp only [otherLines,conjTranspose_sub,conjTranspose_add,conjTranspose_smul,
    conjTranspose_one,kernelLine_dagger,← star_dotProduct]

theorem otherLines_square {x y : ι → ℂ}
    (p : star x ⬝ᵥ y = 0) (s : star y ⬝ᵥ y = star x ⬝ᵥ x) :
    otherLines x y * otherLines x y = (star x ⬝ᵥ x) • otherLines x y := by
  have q : star y ⬝ᵥ x = 0 := by rw [star_dotProduct,p,star_zero]
  have t : (kernelLine x + kernelLine y) * (kernelLine x + kernelLine y) =
      (star x ⬝ᵥ x) • (kernelLine x + kernelLine y) := by
    simp only [add_mul,mul_add,kernelLine_product,s,p,q,zero_smul,add_zero,zero_add,smul_add]
    rfl
  unfold otherLines
  rw [sub_mul,mul_sub,mul_sub,t,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,one_mul,Matrix.mul_smul,mul_one,sub_self,sub_zero,smul_sub]


#print axioms XuGap.kernel_trace_nonneg
#print axioms XuGap.kernel_trace_mul_nonneg
#print axioms XuGap.kernelLine_dagger
#print axioms XuGap.kernelLine_product
#print axioms XuGap.kernelLine_read
#print axioms XuGap.otherLines_dagger
#print axioms XuGap.otherLines_square

end XuGap
