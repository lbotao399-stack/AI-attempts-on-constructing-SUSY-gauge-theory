import XuGap.WardTaperPositive

/-!
# Exact ordinary normalization and the deterministic cap on total mass
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n] (β : ℝ)

theorem constant_density (e : Even n) {m : ℝ} (hm : 0 < m) (U : Config n) :
    density β (fun _ => m) U = XuGap.Measured.Sea.density β m U := by
  by_cases hu : gaugeDensity β U = 0
  · simp [density,XuGap.Measured.Sea.density,hu]
  have hv := congrArg norm (XuGap.Measured.Sea.density_cast β m e U)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (XuGap.Measured.Sea.density_sign β m e hm U),norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (density_nonneg β U)] at hv
  rw [density_pf β (fun i j _ => rfl),vacuum_norm hu m,hv]

theorem constant_total (e : Even n) {m : ℝ} (hm : 0 < m) :
    total β (fun _ : Slot n => m) = XuGap.Measured.Sea.total n β m := by
  rw [total, funext (constant_density β e hm)]
  rfl

theorem total_cap {a b r : Slot n → ℝ} (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hr : ∀ i, 1 ≤ r i) (hb : ∀ i, b i ≤ r i * a i) :
    total β b ≤ Real.sqrt (∏ i, r i) * total β a := by
  unfold total
  rw [← integral_const_mul]
  refine integral_mono (density_int β b) ((density_int β a).const_mul _) fun U => ?_
  change density β b U ≤ Real.sqrt (∏ i, r i) * density β a U
  by_cases hu : gaugeDensity β U = 0
  · simp [density,hu]
  rw [density,density,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (amplitude_cap (native_circle hu) ha hab hr hb)
    (density_nonneg β U)

#print axioms XuGap.WardTaper.constant_density
#print axioms XuGap.WardTaper.constant_total
#print axioms XuGap.WardTaper.total_cap

end XuGap.WardTaper
