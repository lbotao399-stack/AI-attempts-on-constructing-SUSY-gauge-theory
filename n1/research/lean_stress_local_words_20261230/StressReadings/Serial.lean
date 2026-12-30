import StressReadings.Bumps

/-! A single deterministic reading per step for countably many convergent tests. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {ι : Type*}
theorem numbering (ι : Type*) [Countable ι] : Nonempty (ι ↪ ℕ) := by
  obtain ⟨f,h⟩ := Countable.exists_injective_nat ι
  exact ⟨⟨f,h⟩⟩

def clip (x : ℝ) : ℝ := min 1 |x|

theorem clip_cont : Continuous clip := continuous_const.min continuous_id.abs

theorem clip_zero (x : ℝ) : clip x = 0 ↔ x = 0 := by
  unfold clip
  by_cases h : 1 ≤ |x|
  · rw [min_eq_left h]
    constructor
    · norm_num
    · intro e; rw [e,abs_zero] at h; linarith
  · rw [min_eq_right (not_le.mp h).le,abs_eq_zero]

open Classical in
def channel (e : ι ↪ ℕ) (x : ι → ℕ → ℝ) (j m : ℕ) : ℝ :=
  if h : ∃ i, e i = j then width j * clip (x h.choose m) else 0

theorem channel_eq (e : ι ↪ ℕ) (x : ι → ℕ → ℝ) (i : ι) (m : ℕ) :
    channel e x (e i) m = width (e i) * clip (x i m) := by
  have h : ∃ i', e i' = e i := ⟨i, rfl⟩
  rw [channel, dif_pos h, e.injective h.choose_spec]

theorem channel_le (e : ι ↪ ℕ) (x : ι → ℕ → ℝ) (j m : ℕ) :
    |channel e x j m| ≤ width j := by
  have w := width_pos j
  unfold channel
  split
  · rw [abs_mul, abs_of_pos w, abs_of_nonneg (show 0 ≤ clip _ from le_min zero_le_one (abs_nonneg _))]
    exact mul_le_of_le_one_right w.le (min_le_left _ _)
  · rw [abs_zero]; exact w.le

/-- The first coordinate of the pairing chooses a row. The boundary cutoff is the full step. -/
def serial (e : ι ↪ ℕ) (x : ι → ℕ → ℝ) (m : ℕ) : ℝ :=
  channel e x (Nat.unpair m).1 m

theorem visit (e : ι ↪ ℕ) (x : ι → ℕ → ℝ) (i : ι) (t : ℕ) :
    serial e x (Nat.pair (e i) t) = width (e i) * clip (x i (Nat.pair (e i) t)) := by
  simp only [serial,Nat.unpair_pair,channel_eq]

theorem revisit (j : ℕ) : Tendsto (Nat.pair j) atTop atTop :=
  tendsto_atTop_mono (Nat.right_le_pair j) tendsto_id

#print axioms StressReadings.numbering
#print axioms StressReadings.clip
#print axioms StressReadings.clip_cont
#print axioms StressReadings.clip_zero
#print axioms StressReadings.channel
#print axioms StressReadings.channel_eq
#print axioms StressReadings.channel_le
#print axioms StressReadings.serial
#print axioms StressReadings.visit
#print axioms StressReadings.revisit

end StressReadings
