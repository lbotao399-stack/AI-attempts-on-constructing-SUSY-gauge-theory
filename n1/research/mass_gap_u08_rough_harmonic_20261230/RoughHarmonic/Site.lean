import RoughHarmonic.Trace

/-!
# A fourth-power estimate on a translation-invariant finite lattice

The row mass is summed over the internal block. Hence there is no
extra factor for the spin or colour dimension. Phases at the seams
drop out before translation invariance is used.
-/
open Matrix
open scoped Matrix
namespace RoughHarmonic
noncomputable section
variable {I : Type*} [Fintype I]

def rowMass (G : Matrix I I ℂ) (i : I) : ℝ := ∑ j, ‖(G * Gᴴ) i j‖ ^ 2

theorem gram_symm (G : Matrix I I ℂ) (i j : I) :
    ‖(G * Gᴴ) i j‖ = ‖(G * Gᴴ) j i‖ := by
  have h : (G * Gᴴ)ᴴ = G * Gᴴ := by simp
  calc
    _ = ‖(G * Gᴴ)ᴴ i j‖ := by rw [h]
    _ = _ := by simp

section Diagonal
variable [DecidableEq I]

theorem diagonal_fourth (G : Matrix I I ℂ) (b : I → ℂ) :
    fourth (diagonal b * G) =
      ∑ i, ∑ j, ‖b i‖ ^ 2 * ‖b j‖ ^ 2 * ‖(G * Gᴴ) i j‖ ^ 2 := by
  unfold fourth hs
  rw [conjTranspose_mul, diagonal_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc (diagonal b) G Gᴴ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [norm_mul, Pi.star_apply, norm_star]
  ring

/-- Put all four copies of the weight at one endpoint. -/
theorem diagonal_row_bound (G : Matrix I I ℂ) (b : I → ℂ) :
    fourth (diagonal b * G) ≤ ∑ i, ‖b i‖ ^ 4 * rowMass G i := by
  rw [diagonal_fourth]
  let f := fun i j => ‖b i‖ ^ 4 * ‖(G * Gᴴ) i j‖ ^ 2
  have h : (∑ i, ∑ j, f i j) = ∑ i, ‖b i‖ ^ 4 * rowMass G i := by
    simp only [rowMass, Finset.mul_sum, f]
  have h' : (∑ i, ∑ j, f j i) = ∑ i, ‖b i‖ ^ 4 * rowMass G i := by
    rw [Finset.sum_comm]
    exact h
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  have hsum : 2 * (∑ i, ‖b i‖ ^ 4 * rowMass G i) =
      (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) := by rw [h, h', two_mul]
  rw [hsum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold f
  rw [gram_symm G j i]
  nlinarith only [mul_nonneg (sq_nonneg (‖b i‖ ^ 2 - ‖b j‖ ^ 2))
    (sq_nonneg ‖(G * Gᴴ) i j‖)]

end Diagonal

variable {X S : Type*} [Fintype X] [Fintype S]

def siteMass (G : Matrix (X × S) (X × S) ℂ) (x : X) : ℝ :=
  ∑ i, rowMass G (x,i)

theorem sum_site (G : Matrix (X × S) (X × S) ℂ) :
    ∑ x, siteMass G x = fourth G := by
  unfold fourth hs
  rw [Fintype.sum_prod_type]
  rfl

/-- Exact lattice counting factor. Multiplication by the site weight
precedes the Fourier multiplier. -/
theorem site_fourth [DecidableEq X] [DecidableEq S]
    (G : Matrix (X × S) (X × S) ℂ) (b : X → ℂ)
    (hinv : ∀ x y, siteMass G x = siteMass G y) :
    (Fintype.card X : ℝ) * fourth (diagonal (fun xi => b xi.1) * G)
      ≤ (∑ x, ‖b x‖ ^ 4) * fourth G := by
  have h (x : X) : (Fintype.card X : ℝ) * siteMass G x = fourth G := by
    rw [← sum_site]
    calc
      _ = ∑ _ : X, siteMass G x := by simp
      _ = _ := Finset.sum_congr rfl fun y _ => hinv x y
  refine (mul_le_mul_of_nonneg_left (diagonal_row_bound G (fun xi => b xi.1))
    (by positivity : (0 : ℝ) ≤ Fintype.card X)).trans ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  change _ * (∑ i : S, ‖b x‖ ^ 4 * rowMass G (x,i)) ≤ _
  rw [← Finset.mul_sum, mul_left_comm]
  exact le_of_eq (congrArg (fun t => ‖b x‖ ^ 4 * t) (h x))

end
end RoughHarmonic

#print axioms RoughHarmonic.gram_symm
#print axioms RoughHarmonic.diagonal_fourth
#print axioms RoughHarmonic.diagonal_row_bound
#print axioms RoughHarmonic.sum_site
#print axioms RoughHarmonic.site_fourth
