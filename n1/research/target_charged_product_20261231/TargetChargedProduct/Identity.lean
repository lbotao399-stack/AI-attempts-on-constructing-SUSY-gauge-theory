import TargetChargedProduct.Column
import TargetChargedProduct.Normalize
import TargetChargedProduct.Exchange

/-! The physical map is obtained by inverting the column only once. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

variable {r h β : ℕ → ℝ} {M : ℕ → Plane}

theorem ref_ne (hr : ∀ i, 0 < r i) (hh : ∀ i, 0 < h i) :
    reference r h ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hh _).ne'))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hr _).ne'))

theorem undo_column (hr : ∀ i, 0 < r i) (hM : ∀ i, (M i).det ≠ 0) (q : ℕ) :
    (column r M q)⁻¹ = (((r 0 / r q)^4 : ℝ) : ℂ) • steps M 0 q := by
  apply Matrix.inv_eq_right_inv
  have g := Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 (div_pos (hr 0) (hr q)).ne')
  rw [column,inverse_steps,smul_mul_assoc,mul_smul_comm,smul_smul,inv_mul_cancel₀ g,
    one_smul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (nonsingular hM _ _))]

def coordinates (r h β : ℕ → ℝ) (M E : ℕ → Plane) (q : ℕ) : Plane :=
  reference r h • (normalizedProduct (converted r h M) β q * terminal h E q)

theorem literal_reading (hr : ∀ i, 0 < r i) (hh : ∀ i, 0 < h i) (hb : ∀ i, 0 < β i)
    (hM : ∀ i, (M i).det ≠ 0) (E : ℕ → Plane) (q : ℕ) :
    reading r M E q = ((((r q)⁻¹ * β q : ℝ) : ℂ)) • coordinates r h β M E q := by
  rw [reading,undo_column hr hM,smul_mul_assoc,smul_smul,coordinates,normalizedProduct,
    telescope hr hh _ (Nat.zero_le _),terminal,smul_smul,smul_mul_assoc,mul_smul_comm,
    smul_smul,smul_smul,smul_mul_assoc,smul_smul]
  congr 1
  rw [ratio,reference]
  push_cast
  have r₀ := Complex.ofReal_ne_zero.mpr (hr 0).ne'
  have r₁ := Complex.ofReal_ne_zero.mpr (hr q).ne'
  have h₀ := Complex.ofReal_ne_zero.mpr (hh 0).ne'
  have h₁ := Complex.ofReal_ne_zero.mpr (hh q).ne'
  have b₁ := Complex.ofReal_ne_zero.mpr (hb q).ne'
  field_simp

end
end TargetReconstruction.ShortTest.Charged
