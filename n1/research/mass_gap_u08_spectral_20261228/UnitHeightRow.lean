import XuGap.CenteredVariation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Normalize only the projected test row

A projected zero row stays zero. All identities below include it and
do not divide by any source coefficient or eigenvalue.
-/

variable {I : Type} [Fintype I]

def unitDirection (x : Test I) : Test I := (rowLength x : ℂ)⁻¹ • x

theorem length_pos {x : Test I} (h : x ≠ 0) : 0 < rowLength x :=
  Real.sqrt_pos.mpr (row_positive h)

theorem direction_restore (x : Test I) : (rowLength x : ℂ) • unitDirection x = x := by
  by_cases h : x = 0
  · simp [h,unitDirection]
  rw [unitDirection,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (length_pos h).ne')]

theorem direction_point (x y : Test I) :
    ‖unitDirection x ⬝ᵥ y‖ ≤ rowLength y := by
  by_cases h : x = 0
  · simpa only [h,unitDirection,smul_zero,zero_dotProduct,norm_zero] using rowLength_nn y
  have t := row_pair_bound x y
  rw [unitDirection,smul_dotProduct,smul_eq_mul,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (rowLength_nn _),inv_mul_le_iff₀ (length_pos h)]
  exact t

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ}

theorem direction_projection (ha : gaugeDensity β U ≠ 0) (s : ℝ) (x y : Test (Slot n)) :
    unitDirection (x ᵥ* atom U s) ⬝ᵥ y =
      unitDirection (x ᵥ* atom U s) ⬝ᵥ conjugated (conjugated y ᵥ* atom U s) := by
  have h := row_atom_pair ha s x (conjugated y)
  rw [rowMetric,rowMetric,conjugated_twice] at h
  rw [unitDirection,smul_dotProduct,smul_dotProduct,h]

theorem direction_square (ha : gaugeDensity β U ≠ 0) (s : ℝ) (x y : Test (Slot n)) :
    Complex.normSq (unitDirection (x ᵥ* atom U s) ⬝ᵥ y) ≤ rowPower (conjugated y ᵥ* atom U s) := by
  rw [direction_projection ha s x y,Complex.normSq_eq_norm_sq,← rowLength_sq]
  have t := direction_point (x ᵥ* atom U s)
    (conjugated (conjugated y ᵥ* atom U s))
  rw [rowLength_conj] at t
  exact pow_le_pow_left₀ (norm_nonneg _) t 2

theorem direction_bessel (ha : gaugeDensity β U ≠ 0) (S : Finset ℝ) (x y : Test (Slot n)) :
    ∑ s ∈ S, Complex.normSq (unitDirection (x ᵥ* atom U s) ⬝ᵥ y) ≤ rowPower y :=
  (sum_le_sum fun s _ => direction_square ha s x y).trans
    ((spectral_bessel ha S (conjugated y)).trans_eq (rowPower_conj _))

#print axioms XuGap.OriginalMeasure.Occupied.length_pos
#print axioms XuGap.OriginalMeasure.Occupied.direction_restore
#print axioms XuGap.OriginalMeasure.Occupied.direction_point
#print axioms XuGap.OriginalMeasure.Occupied.direction_projection
#print axioms XuGap.OriginalMeasure.Occupied.direction_square
#print axioms XuGap.OriginalMeasure.Occupied.direction_bessel

end XuGap.OriginalMeasure.Occupied
