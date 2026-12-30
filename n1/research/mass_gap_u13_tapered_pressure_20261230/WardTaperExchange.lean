import XuGap.WardTaperContraction

/-!
# Comparison for an exchange of two possible fillings
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n] {β : ℝ} {U V : Config n}
  {a h : Slot n → ℝ} {p p' q F K : ℝ}

theorem exp_lower (he : p ≤ Real.exp K * p') :
    Real.exp (-K) * p ≤ p' := by
  have h := mul_le_mul_of_nonneg_left he (Real.exp_pos (-K)).le
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h

theorem exchange_scalar (hp : 0 ≤ p) (hs : q ≤ p') (hk : 0 ≤ K)
    (he : p ≤ Real.exp K * p') (hf : 0 ≤ F) (h1 : F ≤ 1) :
    (p-q)*F ≤ K*p + (p'-q) := by
  have h := (mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg K) hp).trans (exp_lower he)
  have hb : p-q ≤ K*p + (p'-q) := by linarith
  exact (mul_le_mul_of_nonneg_right hb hf).trans
    (mul_le_of_le_one_right (add_nonneg (mul_nonneg hk hp) (sub_nonneg.mpr hs)) h1)

theorem advance_mono (hv : gaugeDensity β V ≠ 0) (a0 : ∀ i, 0 ≤ a i)
    (a1 : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) :
    native a V ≤ native (advance a h) V :=
  amplitude_mono (native_circle hv) a0 fun i =>
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (a1 i).le) (hh i).le)

theorem exchange_native (hv : gaugeDensity β V ≠ 0)
    (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1) (hh : ∀ i, 0 < h i)
    (hk : 0 ≤ K)
    (he : expense (relative a h (overlap U-overlap V)) (diag h) / 4 ≤ K)
    (hf : 0 ≤ F) (h1 : F ≤ 1) :
    (native a U-native a V)*F ≤ K*native a U + (native (advance a h) V-native a V) :=
  exchange_scalar (amplitude_nn _ _) (advance_mono hv a0 a1 hh) hk
    ((native_signed hv a0 a1 hh).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (amplitude_nn _ _))) hf h1

#print axioms XuGap.WardTaper.exp_lower
#print axioms XuGap.WardTaper.exchange_scalar
#print axioms XuGap.WardTaper.advance_mono
#print axioms XuGap.WardTaper.exchange_native

end XuGap.WardTaper
