import RoughHarmonic.Trace

/-!
# Bounded factors on either side of a fourth-power estimate
-/
open Matrix
open scoped Matrix
namespace RoughHarmonic
noncomputable section
variable {I : Type*} [Fintype I]

/-- The operator estimate in counting norm, expressed on arbitrary columns. -/
def OpBound (M : Matrix I I ℂ) (b : ℝ) : Prop :=
  ∀ v : I → ℂ, ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ b ^ 2 * ∑ i, ‖v i‖ ^ 2

theorem hs_adjoint (A : Matrix I I ℂ) : hs Aᴴ = hs A := by
  unfold hs
  rw [Finset.sum_comm]
  simp

theorem hs_left (M A : Matrix I I ℂ) (b : ℝ) (h : OpBound M b) :
    hs (M * A) ≤ b ^ 2 * hs A := by
  unfold hs
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖A i j‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact h (fun i => A i j)

theorem hs_right (M A : Matrix I I ℂ) (b : ℝ) (h : OpBound M b) :
    hs (A * Mᴴ) ≤ b ^ 2 * hs A := by
  rw [← hs_adjoint (A * Mᴴ), conjTranspose_mul, conjTranspose_conjTranspose, ← hs_adjoint A]
  exact hs_left M Aᴴ b h

theorem fourth_left (M A : Matrix I I ℂ) (b : ℝ) (h : OpBound M b) :
    fourth (M * A) ≤ b ^ 4 * fourth A := by
  unfold fourth
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc M A Aᴴ]
  refine (hs_right M _ b h).trans ?_
  refine (mul_le_mul_of_nonneg_left (hs_left M _ b h) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

theorem fourth_right (M A : Matrix I I ℂ) (b : ℝ) (h : OpBound Mᴴ b) :
    fourth (A * M) ≤ b ^ 4 * fourth A := by
  rw [← fourth_adjoint (A * M), conjTranspose_mul, ← fourth_adjoint A]
  exact fourth_left Mᴴ Aᴴ b h

/-- A sum of two insertions, avoiding any simultaneous diagonalisation. -/
theorem hs_add (A B : Matrix I I ℂ) :
    hs (A + B) ≤ 2 * (hs A + hs B) := by
  unfold hs
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]

theorem fourth_add (A B : Matrix I I ℂ) :
    fourth (A + B) ≤ 8 * (fourth A + fourth B) := by
  have h (X Y : Matrix I I ℂ) : 2 * hs (X * Yᴴ) ≤ fourth X + fourth Y := by
    have hxy := hs_product X Yᴴ
    rw [fourth_adjoint] at hxy
    have hsq : (2 * hs (X * Yᴴ)) ^ 2 ≤ (fourth X + fourth Y) ^ 2 := by
      nlinarith only [hxy, sq_nonneg (fourth X - fourth Y)]
    exact le_of_sq_le_sq hsq (add_nonneg (fourth_nonneg X) (fourth_nonneg Y))
  have h₁ := hs_add (A * Aᴴ) (A * Bᴴ)
  have h₂ := hs_add (B * Aᴴ) (B * Bᴴ)
  have h₃ := hs_add (A * Aᴴ + A * Bᴴ) (B * Aᴴ + B * Bᴴ)
  have ha := h A B
  have hb := h B A
  unfold fourth at *
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  linarith only [h₁, h₂, h₃, ha, hb]

end
end RoughHarmonic

#print axioms RoughHarmonic.hs_adjoint
#print axioms RoughHarmonic.hs_left
#print axioms RoughHarmonic.hs_right
#print axioms RoughHarmonic.fourth_left
#print axioms RoughHarmonic.fourth_right
#print axioms RoughHarmonic.hs_add
#print axioms RoughHarmonic.fourth_add
