import XuGap.AxialKernel

/-!
# A complete partition by distinct squared heights

Each coefficient is a function of the value of the eigenvalue. In
particular repeated eigenvalues always have the same multiplier.
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder
open Finset XuGap.ActualU1PolaritySpectralU01
namespace XuGap.Measured.Sea

variable {I : Type} [Fintype I] [DecidableEq I]
    (V : Matrix I I ℂ) (d : I → ℝ)

def grid : Finset ℝ := univ.image d

def block (x : ℝ) (i : I) : ℝ := if d i = x then 1 else 0

def space (x : ℝ) : Matrix I I ℂ := spec V (block d x)

omit [DecidableEq I] in
theorem grid_mem (i : I) : d i ∈ grid d := mem_image_of_mem d (mem_univ _)

omit [DecidableEq I] in
theorem block_sum : ∑ x ∈ grid d, block d x = 1 := by
  funext i
  simp [sum_apply, block, grid_mem]

theorem space_sum [Nonempty I] (h : V * star V = 1) : ∑ x ∈ grid d, space V d x = 1 := by
  change ∑ x ∈ grid d, specLinear V (block d x) = _
  rw [← map_sum,block_sum]
  exact spec_one V h

theorem space_star (x : ℝ) : star (space V d x) = space V d x := by
  have h : star (Matrix.diagonal (fun i => (block d x i : ℂ))) =
      Matrix.diagonal (fun i => (block d x i : ℂ)) := by
    rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
    simp
  rw [space,spec,star_mul,star_mul,star_star,h,← mul_assoc]

theorem space_cross [Nonempty I] (h : star V * V = 1) {x y : ℝ} (hne : x ≠ y) :
    space V d x * space V d y = 0 := by
  have h₀ : block d x * block d y = 0 := by
    funext i
    by_cases hi : d i = x
    · simp [block,hi,hne]
    · simp [block,hi]
  rw [space,space,spec_mul _ h,h₀]
  exact map_zero (specLinear V)

theorem diag_positive (h : star V * V = 1) (p : (spec V d).PosSemidef) (i : I) :
    0 ≤ d i := by
  have t : (star V * spec V d * V).PosSemidef := p.conjTranspose_mul_mul_same V
  rw [spec,← mul_assoc,← mul_assoc,h,one_mul,mul_assoc,h,mul_one] at t
  have q := Matrix.posSemidef_diagonal_iff.mp t i
  simpa using q

theorem diag_range [Nonempty I] (h : star V * V = 1) (g : V * star V = 1)
    (p : (spec V d).PosSemidef) (q : (1-spec V d).PosSemidef) :
    ∀ x ∈ grid d, 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  have r : (spec V (1-d)).PosSemidef := by rwa [spec_sub,spec_one _ g]
  have e := diag_positive V (1-d) h r i
  exact ⟨diag_positive V d h p i, sub_nonneg.mp e⟩

#print axioms XuGap.Measured.Sea.grid
#print axioms XuGap.Measured.Sea.block
#print axioms XuGap.Measured.Sea.space
#print axioms XuGap.Measured.Sea.grid_mem
#print axioms XuGap.Measured.Sea.block_sum
#print axioms XuGap.Measured.Sea.space_sum
#print axioms XuGap.Measured.Sea.space_star
#print axioms XuGap.Measured.Sea.space_cross
#print axioms XuGap.Measured.Sea.diag_positive
#print axioms XuGap.Measured.Sea.diag_range

end XuGap.Measured.Sea
