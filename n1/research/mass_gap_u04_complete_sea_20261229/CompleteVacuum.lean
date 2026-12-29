import XuGap.CompleteCompare
import XuGap.CompleteTop

/-!
# Fix the massive scalar by the full top reading

Both sides are actual exterior functionals. Applying the degree
rule to all complementary complete pairs determines their relative
normalization on each link configuration.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] {U : Config n} {m β : ℝ} {s : ℂ}
    (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
include ha hm

theorem compare_product (hs : s^2 = 1-(m:ℂ)) (l : List (Line n))
    {k : ℕ} {a : Bra (Slot n)} (h : Degree charge k a) :
    inserted U m 1 * fieldKet U m (insertions 1 l a) =
      s^k * vacuum U m * inserted U m (insertions (1-(m:ℂ)) l a) := by
  induction l generalizing k a with
  | nil => exact compare_word ha hm hs h
  | cons x xs ih =>
    rw [step,step,one_smul,← insertions_put,← insertions_put,map_add,map_add,
      map_smul,smul_eq_mul,mul_add,ih h,ih (h.extend x),pow_add,hs]
    ring

variable (e : Even n)
include e

theorem inserted_empty (hs : s^2 = 1-(m:ℂ)) : inserted U m 1 = vacuum U m := by
  have h := compare_product ha hm hs (chargeBasis n) Degree.unit
  rw [at_one,massive_top U m e,mul_one,pow_zero,one_mul,inserted,LinearMap.comp_apply,
    LinearMap.comp_apply,reconstruct,normalized_fill U e,mul_one] at h
  exact h

theorem physical_scale (hs : s^2 = 1-(m:ℂ))
    {k : ℕ} {a : Bra (Slot n)} (h : Degree charge k a) :
    fieldKet U m a = s^k * inserted U m a := by
  apply mul_left_cancel₀ (vacuum_nonzero β U m e ha hm)
  have he := compare_word ha hm hs h
  rw [inserted_empty ha hm e hs,mul_comm (s^k),mul_assoc] at he
  exact he

#print axioms XuGap.OriginalMeasure.Occupied.Mass.compare_product
#print axioms XuGap.OriginalMeasure.Occupied.Mass.inserted_empty
#print axioms XuGap.OriginalMeasure.Occupied.Mass.physical_scale

end XuGap.OriginalMeasure.Occupied.Mass
