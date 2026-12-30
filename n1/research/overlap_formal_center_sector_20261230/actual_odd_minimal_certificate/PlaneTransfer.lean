import LineGap

/-! A product clock basis can use a different index type from the physical
sites. Congruence by the basis transports both scalar form bounds. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem basis_form_le (B : Matrix J I ℂ) {A H : Op I} (h : A ≤ H) :
    B * A * Bᴴ ≤ B * H * Bᴴ := by
  rw [Matrix.le_iff,← Matrix.sub_mul,← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).mul_mul_conjTranspose_same B

theorem basis_gaps (H : Op I) (g : I → ℂ) (B : Matrix J I ℂ) (bb : B * Bᴴ = 1)
    (lo : (156/10000:ℝ) • (1:Op I) ≤ H)
    (hi : (306/10000:ℝ) • (1:Op I) - (15/1000:ℝ) • Matrix.vecMulVec g (star g) ≤ H) :
    (156/10000:ℝ) • (1:Op J) ≤ B * H * Bᴴ ∧
      (306/10000:ℝ) • (1:Op J) - (15/1000:ℝ) •
        Matrix.vecMulVec (B *ᵥ g) (star (B *ᵥ g)) ≤ B * H * Bᴴ := by
  have a := basis_form_le B lo
  have b := basis_form_le B hi
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,bb,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec] at a b
  exact ⟨a,b⟩

theorem plane_scalar_test {N : Side} (φ : Edge (Site N) → ℝ) (c : Slot)
    (H : Op I) (K : Op J) (g : I → ℂ) (f : J → ℂ)
    (ng : star g ⬝ᵥ g = 1) (nf : star f ⬝ᵥ f = 1)
    (lo : (78/10000:ℝ) • (1:Op I) ≤ H) (lo' : (78/10000:ℝ) • (1:Op J) ≤ K)
    (hi : (228/10000:ℝ) • (1:Op I) - (15/1000:ℝ) • Matrix.vecMulVec g (star g) ≤ H)
    (hi' : (228/10000:ℝ) • (1:Op J) - (15/1000:ℝ) • Matrix.vecMulVec f (star f) ≤ K)
    (B : Matrix (Site N) (I × J) ℂ) (bb : B * Bᴴ = 1)
    (dec : siteLap φ c * B = B * (H ⊗ₖ (1:Op J) + (1:Op I) ⊗ₖ K)) :
    ScalarTest (lineFrame φ c) (spinGround (B *ᵥ twoGround g f)) := by
  obtain ⟨low,high⟩ := plane_gaps H K g f ng nf lo lo' hi hi'
  have b := basis_gaps _ _ B bb low high
  rw [← dec,Matrix.mul_assoc,bb,Matrix.mul_one] at b
  exact line_scalar_test φ c _ b.1 b.2

#print axioms basis_form_le
#print axioms basis_gaps
#print axioms plane_scalar_test
end Actual1655.EvenFlux
