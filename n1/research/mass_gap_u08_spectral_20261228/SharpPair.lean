import XuGap.AtomEnergy

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Dimension-free variation on one line and the contact

Use the full height at both ends. This remains valid for arbitrary
finite subsets, including random selections evaluated pointwise.
-/

theorem project_second {I : Type} [Fintype I] {P A : Matrix I I ℂ}
    (p : P * A = A) (h : Aᵀ = -A) (x y : Test I) :
    (x ᵥ* A) ⬝ᵥ (y ᵥ* P) = (x ᵥ* A) ⬝ᵥ y := by
  rw [skew_tests h,Matrix.vecMul_vecMul,p,skew_tests h,neg_neg]

variable {n : ℕ} [NeZero n] {U : Config n} {β s : ℝ}

def lineAt (U : Config n) (s : ℝ) (x y : Test (Slot n)) : ℂ :=
  (x ᵥ* lineAtom U s) ⬝ᵥ y

def contactAt (U : Config n) (s : ℝ) (x y : Test (Slot n)) : ℂ :=
  (x ᵥ* contactAtom U s) ⬝ᵥ y

theorem line_swap (ha : gaugeDensity β U ≠ 0) (s : ℝ) (x y : Test (Slot n)) :
    lineAt U s x y = -lineAt U s y x :=
  skew_tests (line_skew ha s) x y

theorem contact_swap (ha : gaugeDensity β U ≠ 0) (s : ℝ) (x y : Test (Slot n)) :
    contactAt U s x y = -contactAt U s y x :=
  skew_tests (contact_skew ha s) x y

theorem line_point (ha : gaugeDensity β U ≠ 0) (hs : 0 < s) (x y : Test (Slot n)) :
    Real.sqrt s * ‖lineAt U s x y‖ ≤
      rowLength (x ᵥ* atom U s) * rowLength (y ᵥ* atom U s) := by
  rw [lineAt,← project_second (project_line ha s) (line_skew ha s) x y]
  refine (mul_le_mul_of_nonneg_left (row_pair_bound _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (line_length ha hs x) (rowLength_nn _)

theorem contact_point (ha : gaugeDensity β U ≠ 0) (s : ℝ) (x y : Test (Slot n)) :
    ‖contactAt U s x y‖ ≤
      rowLength (x ᵥ* atom U s) * rowLength (y ᵥ* atom U s) := by
  rw [contactAt,← project_second (project_contact ha s) (contact_skew ha s) x y]
  exact (row_pair_bound _ _).trans_eq (by rw [contact_length ha])

theorem contact_variation (ha : gaugeDensity β U ≠ 0) (S : Finset ℝ)
    (x y : Test (Slot n)) :
    ∑ s ∈ S, ‖contactAt U s x y‖ ≤ rowLength x * rowLength y :=
  (sum_le_sum fun s _ => contact_point ha s x y).trans (spectral_products ha S x y)

theorem line_variation (ha : gaugeDensity β U ≠ 0) {S : Finset ℝ}
    (hp : ∀ s ∈ S, 0 < s) (x y : Test (Slot n)) :
    ∑ s ∈ S, Real.sqrt s * ‖lineAt U s x y‖ ≤ rowLength x * rowLength y :=
  (sum_le_sum fun s h => line_point ha (hp s h) x y).trans (spectral_products ha S x y)

#print axioms XuGap.OriginalMeasure.Occupied.project_second
#print axioms XuGap.OriginalMeasure.Occupied.line_swap
#print axioms XuGap.OriginalMeasure.Occupied.contact_swap
#print axioms XuGap.OriginalMeasure.Occupied.line_point
#print axioms XuGap.OriginalMeasure.Occupied.contact_point
#print axioms XuGap.OriginalMeasure.Occupied.contact_variation
#print axioms XuGap.OriginalMeasure.Occupied.line_variation

end XuGap.OriginalMeasure.Occupied
