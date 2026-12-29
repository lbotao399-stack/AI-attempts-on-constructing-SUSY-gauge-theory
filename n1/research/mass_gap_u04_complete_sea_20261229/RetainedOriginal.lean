import XuGap.RetainedEstimate
import XuGap.RetainedPhysical
import XuGap.RetainedTransfer

/-!
# Retained coefficient bounds on the actual massive links
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ}
    (e : Even n) (ha : gaugeDensity β U ≠ 0) (h0 : 0 ≤ m) (h1 : m ≤ 1)
    (l j : List (Line n))

include e ha h0

theorem retained_mixed :
    √(mixed (inserted U m) l j 1) ≤ splitSum j (complete U m (chargeBasis n) l) := by
  have h := mixed_estimate (chargeBasis n) l j [] e ha h0
  simp only [pairedBra,mixed_transfer,List.append_nil] at h
  exact h

theorem retained_norm :
    √(fullSquares (inserted U m) l 1) ≤ complete U m (chargeBasis n) l [] := by
  have h := full_estimate (chargeBasis n) l [] e ha h0
  rw [pairedBra,full_transfer] at h
  exact h

theorem linear_read :
    (complete U m (chargeBasis n) l [] : ℂ) = inserted U m (fill l) ∧
    0 ≤ complete U m (chargeBasis n) l [] := by
  refine ⟨?_,complete_nonneg _ _ _ e ha h0⟩
  rw [complete_linear _ _ _ e ha,pairedBra,at_one]

include h1

theorem physical_mixed :
    √(mixed (fieldKet U m) l j 1) ≤ splitSum j (complete U m (chargeBasis n) l) :=
  (Real.sqrt_le_sqrt (mixed_cap e ha h0 h1 l j Degree.unit)).trans
    (retained_mixed e ha h0 l j)

theorem retained_chain :
    (vacuum U m).re ≤ √(fullSquares (fieldKet U m) l 1) ∧
    √(fullSquares (fieldKet U m) l 1) ≤ √(fullSquares (inserted U m) l 1) ∧
    √(fullSquares (inserted U m) l 1) ≤ complete U m (chargeBasis n) l [] ∧
    (complete U m (chargeBasis n) l [] : ℂ) = inserted U m (fill l) := by
  refine ⟨?_,Real.sqrt_le_sqrt (full_cap e ha h0 h1 l Degree.unit),
    retained_norm e ha h0 l,(linear_read e ha h0 l).1⟩
  apply le_trans _ (Real.sqrt_le_sqrt (full_lower (fieldKet U m) l 1))
  rw [field_empty,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  exact Complex.re_le_norm _

#print axioms XuGap.OriginalMeasure.Occupied.Mass.retained_mixed
#print axioms XuGap.OriginalMeasure.Occupied.Mass.retained_norm
#print axioms XuGap.OriginalMeasure.Occupied.Mass.linear_read
#print axioms XuGap.OriginalMeasure.Occupied.Mass.physical_mixed
#print axioms XuGap.OriginalMeasure.Occupied.Mass.retained_chain

end XuGap.OriginalMeasure.Occupied.Mass
