import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A concrete massless schedule with a bounded one-step shift

The leading slope is prescribed. We allow a free log correction and
a bounded cutoff-dependent remainder. The inverse coupling will depend
on the cutoff, independently of the period. No evolution equation of
the interacting theory is asserted here.
-/

noncomputable section
open Filter Topology
namespace SectorGap.BareRunning

def slope : ℝ := 3 / Real.pi ^ 2

theorem slope_pos : 0 < slope := by unfold slope; positivity

theorem step_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

def time (j N : ℕ) : ℝ := Real.log 32 + (j + (N:ℝ)) * Real.log 3

theorem time_pos (j N : ℕ) : 0 < time j N := by
  exact add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num))
    (mul_nonneg (by positivity) step_pos.le)

theorem time_eq (j N : ℕ) :
    Real.log (1 / (1 / (32 * 3 ^ j * 3 ^ N))) = time j N := by
  rw [one_div_one_div,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,time]
  ring

theorem time_next (j N : ℕ) : time j (N+1) = time j N + Real.log 3 := by
  unfold time
  push_cast
  ring

theorem time_lim (j : ℕ) : Tendsto (time j) atTop atTop := by
  have h : Tendsto (fun N : ℕ => Real.log 3 * (N:ℝ) + (Real.log 32 + j * Real.log 3))
      atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop step_pos)
  exact h.congr (fun N => by unfold time; ring)

theorem next_log {t : ℝ} (ht : 0 < t) :
    Real.log (1+t) ≤ Real.log (1+(t+Real.log 3)) ∧
    Real.log (1+(t+Real.log 3)) ≤ Real.log (1+t) + Real.log 3 := by
  have h := step_pos
  have d : 0 < 1+t := by linarith
  constructor
  · exact Real.log_le_log d (by linarith)
  have n : 0 < 1+(t+Real.log 3) := by linarith
  have v := Real.log_le_sub_one_of_pos (div_pos n d)
  rw [Real.log_div n.ne' d.ne'] at v
  have a : (1+(t+Real.log 3))/(1+t) ≤ 1+Real.log 3 := by
    rw [div_le_iff₀ d]
    nlinarith
  linarith

theorem log_small (j : ℕ) :
    Tendsto (fun N => Real.log (1+time j N) / time j N) atTop (𝓝 0) := by
  have t := time_lim j
  have u : Tendsto (fun N => 1+time j N) atTop atTop :=
    tendsto_atTop_add_const_left _ _ t
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp u
  have b := (t.const_div_atTop (1:ℝ)).add (tendsto_const_nhds (x := (1:ℝ)))
  have a := h.mul b
  rw [zero_mul] at a
  refine a.congr fun N => ?_
  change Real.log (1+time j N) / (1+time j N) * (1/time j N + 1) = _
  have p := time_pos j N
  field_simp

structure Schedule where
  j : ℕ
  B : ℝ
  b : 0 ≤ B
  E : ℝ
  e : 0 ≤ E
  r : ℕ → ℝ
  low : ∀ N, 0 ≤ r N
  high : ∀ N, r N ≤ E
  step : ∀ N, r N ≤ r (N+1) + slope * Real.log 3 / 2

namespace Schedule
variable (s : Schedule)

def base (N : ℕ) := slope * time s.j N + s.B * Real.log (1+time s.j N) + s.r N
def cost := (slope + s.B) * Real.log 3 + s.E

theorem cost_pos : 0 < s.cost :=
  add_pos_of_pos_of_nonneg (mul_pos (add_pos_of_pos_of_nonneg slope_pos s.b) step_pos) s.e

theorem base_pos (N : ℕ) : 0 < s.base N :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos slope_pos (time_pos _ _))
    (mul_nonneg s.b (Real.log_nonneg (by linarith [time_pos s.j N])))) (s.low N)

theorem increment : 0 < slope * Real.log 3 / 2 := half_pos (mul_pos slope_pos step_pos)

theorem step_bound (N : ℕ) :
    slope * Real.log 3 / 2 ≤ s.base (N+1) - s.base N ∧ s.base (N+1) - s.base N ≤ s.cost := by
  obtain ⟨h,k⟩ := next_log (time_pos s.j N)
  rw [base,base,time_next,cost]
  constructor
  · linarith only [s.step N,mul_le_mul_of_nonneg_left h s.b]
  · linarith only [s.low N,s.high (N+1),mul_le_mul_of_nonneg_left k s.b]

theorem limit (x : ℝ) :
    Tendsto (fun N => (s.base N+x) / time s.j N) atTop (𝓝 slope) := by
  have r : Tendsto (fun N => s.r N / time s.j N) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((time_lim s.j).const_div_atTop s.E)
      (fun N => div_nonneg (s.low N) (time_pos _ _).le)
      (fun N => div_le_div_of_nonneg_right (s.high N) (time_pos _ _).le)
  have h := ((((log_small s.j).const_mul s.B).const_add slope).add r).add
    ((time_lim s.j).const_div_atTop x)
  simp only [mul_zero,add_zero] at h
  refine h.congr fun N => ?_
  have n := time_pos s.j N
  unfold base
  field_simp

/-- One member, with a logarithmic correction and no remainder. -/
def exampleRun (j : ℕ) : Schedule where
  j := j
  B := 1 / Real.pi ^ 2
  b := by positivity
  E := 0
  e := le_rfl
  r _ := 0
  low _ := le_rfl
  high _ := le_rfl
  step _ := by simpa using (half_pos (mul_pos slope_pos step_pos)).le

end Schedule
end SectorGap.BareRunning

#print axioms SectorGap.BareRunning.slope_pos
#print axioms SectorGap.BareRunning.step_pos
#print axioms SectorGap.BareRunning.time_pos
#print axioms SectorGap.BareRunning.time_eq
#print axioms SectorGap.BareRunning.time_next
#print axioms SectorGap.BareRunning.time_lim
#print axioms SectorGap.BareRunning.next_log
#print axioms SectorGap.BareRunning.log_small
#print axioms SectorGap.BareRunning.Schedule.cost_pos
#print axioms SectorGap.BareRunning.Schedule.base_pos
#print axioms SectorGap.BareRunning.Schedule.increment
#print axioms SectorGap.BareRunning.Schedule.step_bound
#print axioms SectorGap.BareRunning.Schedule.limit
