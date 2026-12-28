import XuGap.GaugeCollar
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FinCases

/-!
# The actual adjoint colour matrix of a link

Identify the three real colour directions with the imaginary
quaternions and then complexify. Matrix norms use the Hilbert norm.
-/
noncomputable section
open MeasureTheory Matrix
open scoped Quaternion Matrix.L2OpNorm ComplexConjugate
namespace XuGap

def colorVector (x : Fin 3 → ℝ) : ℍ := ⟨0, x 0, x 1, x 2⟩

def colorCoords (q : ℍ) : Fin 3 → ℝ := ![q.imI, q.imJ, q.imK]

theorem colorVector_injective : Function.Injective colorVector := by
  have h (x : Fin 3 → ℝ) : colorCoords (colorVector x) = x := by
    funext i
    fin_cases i <;> rfl
  exact Function.LeftInverse.injective (g := colorCoords) h

theorem colorVector_sub (x y : Fin 3 → ℝ) :
    colorVector (x - y) = colorVector x - colorVector y := by
  apply Quaternion.ext <;> simp [colorVector]

theorem colorVector_norm (x : Fin 3 → ℝ) :
    ‖colorVector x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [colorVector, Fin.sum_univ_succ, add_assoc]

def realRotation (u : GaugeSU) : Matrix (Fin 3) (Fin 3) ℝ :=
  of fun i j => colorCoords ((u : ℍ) * colorVector (Pi.single j 1) * star (u : ℍ)) i

theorem cyclicReal (a b : ℍ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.mul_re, mul_comm]

theorem rotatedReal (u : GaugeSU) (a : ℍ) :
    ((u : ℍ) * a * star (u : ℍ)).re = a.re := by
  rw [cyclicReal, ← mul_assoc, unitary.star_mul_self_of_mem u.prop, one_mul]

theorem colorVector_expand (x : Fin 3 → ℝ) :
    colorVector x = ∑ j : Fin 3, x j • colorVector (Pi.single j 1) := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  apply Quaternion.ext <;>
    simp [Fin.sum_univ_succ, colorVector, Pi.single_apply, h02, h12, h02.symm, h12.symm]

theorem colorCoords_dot (a b : Fin 3 → ℝ) :
    (colorVector a * star (colorVector b)).re = a ⬝ᵥ b := by
  simp [colorVector, Quaternion.mul_re, dotProduct, Fin.sum_univ_succ, add_assoc]

theorem colorCoords_sum (x : Fin 3 → ℝ) (v : Fin 3 → ℍ) (i : Fin 3) :
    colorCoords (∑ j, x j • v j) i = ∑ j, colorCoords (v j) i * x j := by
  fin_cases i <;> simp [colorCoords, Fin.sum_univ_succ, mul_comm]

theorem rotation_color (u : GaugeSU) (x : Fin 3 → ℝ) :
    colorVector (realRotation u *ᵥ x) = (u : ℍ) * colorVector x * star (u : ℍ) := by
  have h (i : Fin 3) :
      (realRotation u *ᵥ x) i = colorCoords ((u : ℍ) * colorVector x * star (u : ℍ)) i := by
    conv_rhs => rw [colorVector_expand x]
    simp only [mulVec, dotProduct, realRotation, of_apply, Finset.mul_sum, Finset.sum_mul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    exact (colorCoords_sum x (fun j => (u : ℍ) * colorVector (Pi.single j 1) *
      star (u : ℍ)) i).symm
  apply Quaternion.ext
  · rw [rotatedReal]
    rfl
  · exact h 0
  · exact h 1
  · exact h 2

theorem realRotation_mul (u v : GaugeSU) :
    realRotation (u * v) = realRotation u * realRotation v := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply colorVector_injective
  rw [← mulVec_mulVec, rotation_color, rotation_color, rotation_color,
    Submonoid.coe_mul, StarMul.star_mul]
  simp only [mul_assoc]

theorem realRotation_one : realRotation 1 = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply colorVector_injective
  rw [rotation_color, one_mulVec, Submonoid.coe_one, star_one, one_mul, mul_one]

theorem realRotation_transpose (u : GaugeSU) :
    (realRotation u)ᵀ = realRotation u⁻¹ := by
  have h (x y : Fin 3 → ℝ) :
      (realRotation u *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (realRotation u⁻¹ *ᵥ y) := by
    rw [← colorCoords_dot, ← colorCoords_dot, rotation_color, rotation_color]
    change ((u : ℍ) * colorVector x * star (u : ℍ) * star (colorVector y)).re =
      (colorVector x * star (star (u : ℍ) * colorVector y * star (star (u : ℍ)))).re
    simp only [StarMul.star_mul, star_star, mul_assoc]
    rw [cyclicReal (u : ℍ)]
    simp only [mul_assoc]
  ext i j
  simpa [mulVec, transpose_apply] using h (Pi.single i 1) (Pi.single j 1)

theorem realRotation_continuous : Continuous realRotation := by
  apply continuous_matrix
  intro i j
  have h : Continuous (fun u : GaugeSU =>
      (u : ℍ) * colorVector (Pi.single j 1) * star (u : ℍ)) :=
    (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star
  fin_cases i
  · exact Quaternion.continuous_imI.comp h
  · exact Quaternion.continuous_imJ.comp h
  · exact Quaternion.continuous_imK.comp h

theorem rotation_displacement (u : GaugeSU) (a : ℍ) :
    ‖(u : ℍ) * a * star (u : ℍ) - a‖ ≤ 2 * ‖(u : ℍ) - 1‖ * ‖a‖ := by
  have ht : (u : ℍ) * a * star (u : ℍ) - a =
      ((u : ℍ) - 1) * a * star (u : ℍ) + a * star ((u : ℍ) - 1) := by
    rw [star_sub, star_one, sub_mul, one_mul, sub_mul, mul_sub, mul_one]
    abel
  rw [ht]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, Quaternion.norm_star, Quaternion.norm_star,
    gaugeUnitNorm, mul_one]
  exact le_of_eq (by ring)

theorem realRotation_bound (u : GaugeSU) (x : Fin 3 → ℝ) :
    ∑ i, ((realRotation u *ᵥ x) i - x i) ^ 2 ≤
      (2 * ‖(u : ℍ) - 1‖) ^ 2 * ∑ i, (x i) ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (rotation_displacement u (colorVector x)) 2
  rw [← rotation_color, ← colorVector_sub, colorVector_norm, mul_pow, colorVector_norm] at h
  exact h

def adjColor (u : GaugeSU) : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.ofRealHom.mapMatrix (realRotation u)

theorem adjColor_apply (u : GaugeSU) (i j : Fin 3) :
    adjColor u i j = (realRotation u i j : ℂ) := rfl

theorem adjColor_continuous : Continuous adjColor := by
  apply continuous_matrix
  intro i j
  exact Complex.continuous_ofReal.comp
    ((continuous_apply j).comp ((continuous_apply i).comp realRotation_continuous))

theorem adjColor_real (u : GaugeSU) (i j : Fin 3) :
    conj (adjColor u i j) = adjColor u i j := by
  simp only [adjColor_apply, Complex.conj_ofReal]

theorem adjColor_mul (u v : GaugeSU) : adjColor (u * v) = adjColor u * adjColor v := by
  simp only [adjColor, realRotation_mul, map_mul]

theorem adjColor_one : adjColor 1 = 1 := by
  rw [adjColor, realRotation_one, map_one]

theorem adjColor_star (u : GaugeSU) : star (adjColor u) = adjColor u⁻¹ := by
  ext i j
  change star (adjColor u j i) = adjColor u⁻¹ i j
  rw [adjColor_apply,
    adjColor_apply, ← realRotation_transpose, transpose_apply, Complex.star_def,
    Complex.conj_ofReal]

theorem adjColor_unitary (u : GaugeSU) : adjColor u ∈ unitary _ := by
  rw [unitary.mem_iff, adjColor_star, ← adjColor_mul, ← adjColor_mul,
    inv_mul_cancel, mul_inv_cancel, adjColor_one]
  exact ⟨rfl, rfl⟩

theorem adjColor_re (u : GaugeSU) (x : Fin 3 → ℂ) (i : Fin 3) :
    ((adjColor u *ᵥ x) i).re = (realRotation u *ᵥ fun j => (x j).re) i := by
  simp [mulVec, dotProduct, Complex.re_sum, adjColor_apply]

theorem adjColor_im (u : GaugeSU) (x : Fin 3 → ℂ) (i : Fin 3) :
    ((adjColor u *ᵥ x) i).im = (realRotation u *ᵥ fun j => (x j).im) i := by
  simp [mulVec, dotProduct, Complex.im_sum, adjColor_apply]

theorem color_sq_sum {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    ∑ i, ‖x i‖ ^ 2 = (∑ i, (x i).re ^ 2) + ∑ i, (x i).im ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Finset.sum_add_distrib]
  simp only [sq]

theorem adjColor_bound (u : GaugeSU) (x : Fin 3 → ℂ) :
    (∑ i, ‖((adjColor u - 1) *ᵥ x) i‖ ^ 2) ≤
      (2 * ‖(u : ℍ) - 1‖) ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  rw [sub_mulVec, one_mulVec, color_sq_sum, color_sq_sum, mul_add]
  simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im, adjColor_re, adjColor_im]
  exact add_le_add (realRotation_bound _ _) (realRotation_bound _ _)

theorem matrixHilbertBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ x : ι → ℂ, (∑ i, ‖(A *ᵥ x) i‖ ^ 2) ≤ r ^ 2 * ∑ i, ‖x i‖ ^ 2) :
    ‖A‖ ≤ r := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact ha (WithLp.equiv 2 (ι → ℂ) x)

theorem adjColor_norm (u : GaugeSU) : ‖adjColor u - 1‖ ≤ 2 * ‖(u : ℍ) - 1‖ :=
  matrixHilbertBound _ (by positivity) (adjColor_bound u)

end XuGap

#print axioms XuGap.colorVector_injective
#print axioms XuGap.colorVector_sub
#print axioms XuGap.colorVector_norm
#print axioms XuGap.cyclicReal
#print axioms XuGap.rotatedReal
#print axioms XuGap.colorVector_expand
#print axioms XuGap.colorCoords_dot
#print axioms XuGap.colorCoords_sum
#print axioms XuGap.rotation_color
#print axioms XuGap.realRotation_mul
#print axioms XuGap.realRotation_one
#print axioms XuGap.realRotation_transpose
#print axioms XuGap.realRotation_continuous
#print axioms XuGap.rotation_displacement
#print axioms XuGap.realRotation_bound
#print axioms XuGap.adjColor_apply
#print axioms XuGap.adjColor_continuous
#print axioms XuGap.adjColor_real
#print axioms XuGap.adjColor_mul
#print axioms XuGap.adjColor_one
#print axioms XuGap.adjColor_star
#print axioms XuGap.adjColor_unitary
#print axioms XuGap.adjColor_re
#print axioms XuGap.adjColor_im
#print axioms XuGap.color_sq_sum
#print axioms XuGap.adjColor_bound
#print axioms XuGap.matrixHilbertBound
#print axioms XuGap.adjColor_norm
