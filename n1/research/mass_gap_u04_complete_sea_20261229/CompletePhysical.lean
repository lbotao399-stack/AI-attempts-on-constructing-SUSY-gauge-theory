import XuGap.CompleteVacuum
import XuGap.CompleteExpansion
import Mathlib.Data.Real.Sqrt

/-!
# The actual source rule from zero through unit mass
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

def rescale (m : ℝ) : ℂ := (√(1-m) : ℝ)

theorem rescale_sq {m : ℝ} (h : m ≤ 1) : rescale m ^ 2 = 1-(m:ℂ) := by
  rw [rescale,← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr h),Complex.ofReal_sub,
    Complex.ofReal_one]

variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ}
    (e : Even n) (ha : gaugeDensity β U ≠ 0) (h0 : 0 ≤ m) (h1 : m ≤ 1)
include e ha h0 h1

theorem source_rule {k : ℕ} {a : Bra (Slot n)} (h : Degree charge k a) :
    fieldKet U m a = rescale m ^ k * inserted U m a := by
  rcases h0.eq_or_lt with rfl | hm
  · simp only [inserted,LinearMap.comp_apply,Complex.ofReal_zero,at_zero,
      original,masslessTuning,rescale,sub_zero,Real.sqrt_one,Complex.ofReal_one,one_pow,one_mul]
  · exact physical_scale ha hm e (rescale_sq h1) h

theorem ordered_rule (f : List (Test (Slot n))) :
    fieldKet U m (visit charge f 1) =
      rescale m ^ f.length * original U
        (insertions (m:ℂ) (chargeBasis n) (visit charge f 1)) :=
  source_rule e ha h0 h1 (degree_visit f)

theorem physical_moment (l : List (Line n)) :
    fieldKet U m (pairedBra l) =
      (((1-m)^l.length * moment U m (chargeBasis n) l : ℝ) : ℂ) := by
  rw [source_rule e ha h0 h1 (degree_paired l),pow_mul,rescale_sq h1,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one,
    expansion _ _ _ e ha]
  rfl

theorem vacuum_polynomial :
    vacuum U m = (moment U m (chargeBasis n) [] : ℂ) := by
  have h := physical_moment e ha h0 h1 []
  rw [pairedBra,field_empty,List.length_nil,pow_zero,one_mul] at h
  exact h

theorem all_positive (l : List (Line n)) :
    0 ≤ (fieldKet U m (pairedBra l)).re ∧ (fieldKet U m (pairedBra l)).im = 0 := by
  rw [physical_moment e ha h0 h1,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) _) (moment_nonneg _ _ e ha h0),rfl⟩

theorem vacuum_at_most_one : (vacuum U m).re ≤ 1 := by
  rw [vacuum_polynomial e ha h0 h1,Complex.ofReal_re]
  exact moment_bound e ha h0 h1

#print axioms XuGap.OriginalMeasure.Occupied.Mass.rescale
#print axioms XuGap.OriginalMeasure.Occupied.Mass.rescale_sq
#print axioms XuGap.OriginalMeasure.Occupied.Mass.source_rule
#print axioms XuGap.OriginalMeasure.Occupied.Mass.ordered_rule
#print axioms XuGap.OriginalMeasure.Occupied.Mass.physical_moment
#print axioms XuGap.OriginalMeasure.Occupied.Mass.vacuum_polynomial
#print axioms XuGap.OriginalMeasure.Occupied.Mass.all_positive
#print axioms XuGap.OriginalMeasure.Occupied.Mass.vacuum_at_most_one

end XuGap.OriginalMeasure.Occupied.Mass
