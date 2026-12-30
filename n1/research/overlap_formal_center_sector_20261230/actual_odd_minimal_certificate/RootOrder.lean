import OddCartan

/-! A finite Loewner comparison. Diagonalize the difference, not both
operators at once. This avoids a commutativity assumption. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

open scoped ComplexOrder in
omit [Fintype I] [DecidableEq I] in
theorem diag_re_pos (X : Op I) (h : 0 ≤ X) (i : I) : 0 ≤ (X i i).re :=
  (Complex.nonneg_iff.mp ((Matrix.nonneg_iff_posSemidef.mp h).diag_nonneg)).1

theorem square_compare (X Y : Op I) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hs : X * X ≤ Y * Y) : X ≤ Y := by
  obtain ⟨V,d,h⟩ := spectral_exists (Y-X)
    ((IsSelfAdjoint.of_nonneg hy).sub (.of_nonneg hx))
  rw [← sub_nonneg,h,← spectral_zero V,spectral_le]
  let P := twist (star V)
  have e : P Y - P X = Matrix.diagonal (fun i => (d i:ℂ)) := by
    rw [← map_sub,h]
    exact twist_inv V _
  have ay := twist_mono (star V) hy
  rw [map_zero] at ay
  have s := twist_mono (star V) (sub_nonneg.mpr hs)
  rw [map_zero,map_sub,map_mul,map_mul] at s
  change 0 ≤ P Y * P Y - P X * P X at s
  have eq : P Y * P Y - P X * P X =
      P Y * (P Y - P X) + (P Y - P X) * P X := by
    rw [mul_sub,sub_mul]; abel
  rw [eq,e] at s
  intro i
  have g := diag_re_pos _ s i
  have y := diag_re_pos (P Y) ay i
  have b := congrArg (fun M : Op I => (M i i).re) e
  simp only [Matrix.sub_apply,Complex.sub_re,Matrix.diagonal_apply_eq,Complex.ofReal_re] at b
  simp only [Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero] at g
  change 0 ≤ d i
  nlinarith

def lowerR (B : Op I) := (983/1000:ℝ) • (1:Op I) + (7/1000:ℝ) • B

theorem square_chord (B : Op I) (lo : 0 ≤ B) (hi : B ≤ (4:ℝ) • (1:Op I)) :
    lowerR B * lowerR B ≤ (967/1000:ℝ) • (1:Op I) + (15/1000:ℝ) • B := by
  obtain ⟨V,d,h⟩ := spectral_exists B (.of_nonneg lo)
  rw [h,← spectral_zero V,spectral_le] at lo
  rw [h,← spectral_one V,spectral_smul,spectral_le] at hi
  rw [lowerR,h,← spectral_one V,spectral_smul,spectral_smul,spectral_add,spectral_mul,
    spectral_smul,spectral_smul,spectral_add,spectral_le]
  intro i
  have l : 0 ≤ d i := lo i
  have u := hi i
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at u ⊢
  nlinarith [mul_le_mul_of_nonneg_right u l]

#print axioms diag_re_pos
#print axioms square_compare
#print axioms square_chord
end Actual1655.EvenFlux
