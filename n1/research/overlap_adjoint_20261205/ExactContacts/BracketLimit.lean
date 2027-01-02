import ExactContacts.Bounds

/-!
# Exact limits and finite tests for both bounds
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

namespace Bracket

variable {f : ℝ → ℝ} {x c : ℝ} (a : Bracket f x)
include a

theorem limits :
    Tendsto (fun z => f z / z^4) (𝓝[>] (0:ℝ)) (𝓝 x) ∧
    Tendsto (fun z => (32*f (z/2) - f z) / z^4) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  have h : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z ∧ z ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with z u v
    exact ⟨u,le_of_lt v⟩
  have v : Tendsto (fun z : ℝ => z * f 1) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Set.Ioi 0) (show Tendsto (fun z : ℝ => z) (𝓝 0) (𝓝 0) from tendsto_id)).mul_const (f 1)
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun z => x + z*f 1) _ (𝓝 x) by simpa using v.const_add x) ?_ ?_
    · exact h.mono fun z t => (le_div_iff₀' (pow_pos t.1 4)).mpr (a.upper z t.1.le)
    exact h.mono fun z t => (div_le_iff₀' (pow_pos t.1 4)).mpr
      ((a.error z t.1.le t.2).trans_eq (by ring))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun z => x-z*f 1) _ (𝓝 x) by simpa using v.const_sub x)
    tendsto_const_nhds ?_ ?_
  · refine h.mono fun z t => (le_div_iff₀' (pow_pos t.1 4)).mpr ?_
    linarith only [a.upper (z/2) (half_pos t.1).le,a.error z t.1.le t.2]
  exact h.mono fun z t => (div_le_iff₀' (pow_pos t.1 4)).mpr (a.lower z t.1.le)

theorem test_lower : c < x ↔ ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ z^4*c < 32*f (z/2) - f z := by
  constructor
  · intro e
    have bounds : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z ∧ z ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with z u v
      exact ⟨u,le_of_lt v⟩
    obtain ⟨z,b,h,t⟩ := ((a.limits.2.eventually_const_lt e).and bounds).exists
    exact ⟨z,h,t,(lt_div_iff₀' (pow_pos h 4)).mp b⟩
  rintro ⟨z,u,_,t⟩
  exact lt_of_mul_lt_mul_left (t.trans_le (a.lower z u.le)) (by positivity)

theorem test_upper : x < c ↔ ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ f z < z^4*c := by
  constructor
  · intro e
    have bounds : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z ∧ z ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with z u v
      exact ⟨u,le_of_lt v⟩
    obtain ⟨z,b,h,t⟩ := ((a.limits.1.eventually_lt_const e).and bounds).exists
    exact ⟨z,h,t,(div_lt_iff₀' (pow_pos h 4)).mp b⟩
  rintro ⟨z,u,_,t⟩
  exact lt_of_mul_lt_mul_left ((a.upper z u.le).trans_lt t) (by positivity)

end Bracket

end ExactContacts.Marked
