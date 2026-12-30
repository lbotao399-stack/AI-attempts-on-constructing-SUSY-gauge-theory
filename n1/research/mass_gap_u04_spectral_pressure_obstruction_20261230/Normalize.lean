import SoftRank.Physical
import SoftRank.Gain

/-! Normalize in the original complex vacuum with the actual ordered contact. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped ComplexOrder
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01
variable {n : ℕ} [NeZero n] {β m t b : ℝ} {p r : ℕ}
  {U : Config n} {keep : ℝ → Bool}
variable {R : ℝ} {k : ℕ}
open XuGap.OriginalMeasure XuGap.WardGram
variable {s D L : ℝ}
open MeasureTheory
variable {V : Set (Config n)} {c : ℝ}
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1GaugeContinuityU01
open Filter Topology
variable {u a : ℝ} {ξ : Slot n → ℂ}

theorem exact_numerator (e : Even n) (hm : 0 ≤ m) (ha : 0 < a)
    (β u : ℝ) (z : Config n → Slot n → ℂ) :
    numerator β m 2 (fun U => sensor a u m U (z U)) =
      ((a/u * gain β m z : ℝ):ℂ) := by
  unfold numerator gain
  simp_rw [weighted e hm ha]
  rw [integral_complex_ofReal,integral_const_mul]

theorem exact_expectation (e : Even n) (hm : 0 ≤ m) (ha : 0 < a)
    (β u : ℝ) (z : Config n → Slot n → ℂ) :
    expectation β m 2 (fun U => sensor a u m U (z U)) =
      ((a/u * gain β m z / base β m n:ℝ):ℂ) := by
  rw [expectation,exact_numerator e hm ha,← original_base e hm,Complex.ofReal_div]

theorem lower_read (e : Even n) (hm : 0 ≤ m) (ha : 0 < a) (ht : 0 < t)
    (hb : 0 < base β m n) {z : Config n → Slot n → ℂ} (hg : base β m n/16 ≤ gain β m z) :
    a/(8*t) ≤ ‖expectation β m 2 (fun U => sensor a (t/2) m U (z U))‖ := by
  rw [exact_expectation e hm ha,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  apply (le_div_iff₀ hb).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ a/(t/2)))
  exact le_of_eq (by ring)

#print axioms SoftRank.exact_numerator
#print axioms SoftRank.exact_expectation
#print axioms SoftRank.lower_read

end SoftRank
end
