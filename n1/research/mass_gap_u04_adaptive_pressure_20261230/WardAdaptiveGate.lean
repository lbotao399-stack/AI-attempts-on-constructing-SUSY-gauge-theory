import XuGap.WardAdaptiveStop
import XuGap.WardAdaptiveFirst
import XuGap.WardGramIncrement

/-!
# First scale with effective count at most sixteen for the original admitted kernel
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01

open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {n : ℕ} [NeZero n] (β m : ℝ)

variable {b : ℝ}

def gate (b : ℝ) (j : ℕ) : Set (Config n) :=
  {U | measuredCount β m 2 (radius b j) U ≤ 16*density β m 2 (radius b j) U}

theorem gate_measurable (hb : 0 < b) (j : ℕ) :
    MeasurableSet (gate (n := n) β m b j) :=
  measurableSet_le (measured_continuous β m 2 _ (radius_pos hb _)).measurable
    (continuous_const.mul (density_continuous _ _ _ _)).measurable

theorem gate_test (hb : 0 < b) (U : Config n) (hu : gaugeDensity β U ≠ 0) (j : ℕ) :
    U ∈ gate β m b j ↔ count (kernel U m) 2 (radius b j) ≤ 16 := by
  have h : 0 < density β m 2 (radius b j) U :=
    mul_pos (lt_of_le_of_ne (density_nonneg _ _) (Ne.symm hu)) (pressure_pos _ _ (radius_pos hb _))
  change density β m 2 (radius b j) U * _ ≤ 16 * density β m 2 (radius b j) U ↔ _
  rw [mul_comm 16]
  exact ⟨fun he => le_of_mul_le_mul_left he h, fun he => mul_le_mul_of_nonneg_left he h.le⟩

theorem gate_terminal {J : ℕ} (hm : 0 < m) (hu : m ≤ 1) (hb : 0 < b)
    (he : EndAt (slotCount n) m b J) (U : Config n) :
    U ∈ gate β m b J := by
  by_cases hp : gaugeDensity β U = 0
  · simp [gate,measuredCount,density,hp]
  exact (gate_test β m hb U hp J).mpr (cap_end β m hm hu hb he U hp)

theorem gate_first (hb : 0 < b) (U : Config n) (hu : gaugeDensity β U ≠ 0) {j : ℕ}
    (hj : U ∈ firstHit (gate β m b) j) :
    count (kernel U m) 2 (radius b j) ≤ 16 ∧
      (j=0 ∨ 16 ≤ count (kernel U m) 2 (radius b (j-1))) := by
  refine ⟨(gate_test β m hb U hu j).mp hj.1,?_⟩
  rcases firstHit_prev _ hj with h | h
  · exact .inl h
  exact .inr (lt_of_not_ge (fun hh => h ((gate_test β m hb U hu _).mpr hh))).le

#print axioms XuGap.WardAdaptive.gate
#print axioms XuGap.WardAdaptive.gate_measurable
#print axioms XuGap.WardAdaptive.gate_test
#print axioms XuGap.WardAdaptive.gate_terminal
#print axioms XuGap.WardAdaptive.gate_first

end XuGap.WardAdaptive
