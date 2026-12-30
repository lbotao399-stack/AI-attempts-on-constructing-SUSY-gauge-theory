import XuGap.WardTaperDensity
import XuGap.WardTaperCap
import XuGap.FreeOverlap

/-!
# A strictly positive normalization for every nonnegative profile
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n] (β : ℝ)

theorem density_mono {a b : Slot n → ℝ} (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (U : Config n) : density β a U ≤ density β b U := by
  by_cases hu : gaugeDensity β U = 0
  · simp [density,hu]
  exact mul_le_mul_of_nonneg_left (amplitude_mono (native_circle hu) ha hab) (density_nonneg β U)

theorem free_pos (e : Even n) : 0 < density β (fun _ : Slot n => 0) 1 := by
  have hg := density_at_one n β
  apply mul_pos hg
  apply Real.sqrt_pos.mpr
  have hr : rem (fun _ : Slot n => 0) = 1 := by simp [rem,diag]
  rw [hr,base,Matrix.one_mul,sub_sub_cancel]
  exact norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp (free_overlap_unit β e hg.ne')).ne_zero

theorem total_pos (e : Even n) {a : Slot n → ℝ} (ha : ∀ i, 0 ≤ a i) : 0 < total β a := by
  letI := links_full n
  letI := links_probability n
  have hp : 0 < density β a 1 :=
    (free_pos β e).trans_le (density_mono β (fun _ => le_refl 0) ha 1)
  exact (density_cont β a).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (density_nn β a) hp.ne'

theorem total_mono {a b : Slot n → ℝ} (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) :
    total β a ≤ total β b :=
  integral_mono (density_int β _) (density_int β _) (density_mono β ha hab)

#print axioms XuGap.WardTaper.density_mono
#print axioms XuGap.WardTaper.free_pos
#print axioms XuGap.WardTaper.total_pos
#print axioms XuGap.WardTaper.total_mono

end XuGap.WardTaper
