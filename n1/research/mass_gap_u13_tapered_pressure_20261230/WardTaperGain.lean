import XuGap.WardTaperCover

/-!
# The full gauge density pays for variation, including the smooth cutoff collar
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n] {β : ℝ} {U V : Config n}
  {a h : Slot n → ℝ} {D P : ℝ}

theorem keep_support (hu : gaugeDensity β U ≠ 0)
    (hg : gaugeDensity β U ≤ Real.exp (-D) * gaugeDensity β V) : gaugeDensity β V ≠ 0 := by
  intro hv
  rw [hv,mul_zero] at hg
  exact hu (le_antisymm hg (density_nonneg β U))

theorem gain (hg : gaugeDensity β U ≤ Real.exp (-D) * gaugeDensity β V)
    (hb : native a U ≤ Real.exp P * native (advance a h) V) :
    density β a U ≤ Real.exp (P-D) * density β (advance a h) V := by
  rw [density,density,sub_eq_add_neg,Real.exp_add]
  refine (mul_le_mul hg hb (amplitude_nn _ _)
    (mul_nonneg (Real.exp_pos _).le (density_nonneg β V))).trans ?_
  exact le_of_eq (by ring)

theorem gain_signed (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1) (hh : ∀ i, 0 < h i)
    (hu : gaugeDensity β U ≠ 0) (hg : gaugeDensity β U ≤ Real.exp (-D) * gaugeDensity β V)
    (he : expense (relative a h (overlap U-overlap V)) (diag h) / 4 ≤ P) :
    density β a U ≤ Real.exp (P-D) * density β (advance a h) V :=
  gain hg ((native_signed (keep_support hu hg) a0 a1 hh).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (amplitude_nn _ _)))

#print axioms XuGap.WardTaper.keep_support
#print axioms XuGap.WardTaper.gain
#print axioms XuGap.WardTaper.gain_signed

end XuGap.WardTaper
