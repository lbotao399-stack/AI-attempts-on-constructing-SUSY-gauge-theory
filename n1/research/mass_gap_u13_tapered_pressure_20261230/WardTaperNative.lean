import XuGap.WardTaperEntries
import XuGap.SeaPlane

/-!
# Endpoint comparison on the physical half-overlap matrix
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01

namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n] {β : ℝ}

theorem circle_of_budget {I : Type*} [Fintype I] [DecidableEq I] (D : Matrix I I ℂ)
    (hd : (1-D)ᴴ * (1-D) = 1-Dᴴ * D) : circle (1-D) := by
  rw [circle]
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr hd.symm)
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
  noncomm_ring

theorem native_circle {U : Config n} (hu : gaugeDensity β U ≠ 0) :
    circle (1-overlap U) := by
  have h := XuGap.Measured.Sea.square_complement U hu
  rw [← XuGap.Measured.Sea.square_actual U hu, Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose] at h
  exact circle_of_budget _ h

def native (a : Slot n → ℝ) (U : Config n) := amplitude a (1-overlap U)

variable {U V : Config n} {a h : Slot n → ℝ}

theorem native_pos (hv : gaugeDensity β V ≠ 0) (a0 : ∀ i, 0 ≤ a i)
    (a1 : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) :
    0 < native (advance a h) V := advance_pos (native_circle hv) a0 a1 hh

theorem native_signed (hv : gaugeDensity β V ≠ 0) (a0 : ∀ i, 0 ≤ a i)
    (a1 : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) :
    native a U ≤ Real.exp (expense (relative a h (overlap U-overlap V)) (diag h) / 4) *
      native (advance a h) V := by
  have he := signed (O' := 1-overlap U) (native_circle hv) a0 a1 hh
  rw [sub_sub_sub_cancel_left] at he
  exact he

theorem native_unsigned (hv : gaugeDensity β V ≠ 0) (a0 : ∀ i, 0 ≤ a i)
    (a1 : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) (h1 : ∀ i, h i ≤ 1) :
    native a U ≤ Real.exp (((∑ i, h i^2) + 3 * XuGap.WardGram.energy (relative a h (overlap U-overlap V))) / 4) *
      native (advance a h) V := by
  have he := unsigned (O' := 1-overlap U) (native_circle hv) a0 a1 hh h1
  rw [sub_sub_sub_cancel_left] at he
  exact he

#print axioms XuGap.WardTaper.circle_of_budget
#print axioms XuGap.WardTaper.native_circle
#print axioms XuGap.WardTaper.native
#print axioms XuGap.WardTaper.native_pos
#print axioms XuGap.WardTaper.native_signed
#print axioms XuGap.WardTaper.native_unsigned

end XuGap.WardTaper
