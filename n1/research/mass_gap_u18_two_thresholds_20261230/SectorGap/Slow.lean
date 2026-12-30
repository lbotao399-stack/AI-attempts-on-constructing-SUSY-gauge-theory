import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A qualitative ultraviolet test

One complex component tends to zero along an exponential grid, yet its
modulus exceeds each geometric upper bound arbitrarily far out.
Different tests of a finite regulator may use different late boxes.
-/

noncomputable section
open Filter Topology

namespace SectorGap.Probe

def Slow (a : ℕ → ℂ) : Prop :=
  Tendsto a atTop (𝓝 0) ∧ ∀ C σ : ℝ, 0 < σ → σ < 1 → ∃ᶠ m in atTop, C * σ ^ m < ‖a m‖

def Seen {ι : Type*} (l : Filter ι) (v : ℕ → ι → ℂ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∃ᶠ z in l, ‖v m z‖ ≤ ε) ∧
  ∀ C σ : ℝ, 0 < σ → σ < 1 → ∃ᶠ m in atTop, ∃ᶠ z in l, C * σ ^ m ≤ ‖v m z‖

theorem seen_iff {ι : Type*} {l : Filter ι} [NeBot l] {v : ℕ → ι → ℂ} {a : ℕ → ℂ}
    (h : ∀ m, Tendsto (v m) l (𝓝 (a m))) : Seen l v ↔ Slow a := by
  constructor
  · rintro ⟨up,lo⟩
    constructor
    · refine Metric.tendsto_nhds.2 fun ε he => ?_
      filter_upwards [up (ε / 2) (half_pos he)] with m hm
      rw [dist_zero_right]
      exact (le_of_tendsto_of_frequently (h m).norm hm).trans_lt (half_lt_self he)
    · intro C σ s0 s1
      refine (lo (C + 1) σ s0 s1).mono fun m hm => ?_
      have p : C * σ ^ m < (C + 1) * σ ^ m :=
        mul_lt_mul_of_pos_right (lt_add_one C) (pow_pos s0 m)
      exact p.trans_le (isClosed_Ici.mem_of_frequently_of_tendsto hm (h m).norm)
  · rintro ⟨up,lo⟩
    constructor
    · intro ε he
      filter_upwards [up.norm.eventually_lt_const (by simpa using he : ‖(0 : ℂ)‖ < ε)] with m hm
      exact ((h m).norm.eventually_lt_const hm).frequently.mono fun _ e => e.le
    · intro C σ s0 s1
      refine (lo C σ s0 s1).mono fun m hm => ?_
      exact ((h m).norm.eventually_const_lt hm).frequently.mono fun _ e => e.le

/-- No exponential bound even after dropping a finite prefix. -/
theorem Slow.tail {a : ℕ → ℂ} (h : Slow a) (N : ℕ) (L σ : ℝ) (s0 : 0 < σ) (s1 : σ < 1)
    (b : ∀ m, ‖a (m + N)‖ ≤ L * σ ^ m) : False := by
  obtain ⟨m, hm, ge⟩ := ((h.2 (L / σ ^ N) σ s0 s1).and_eventually (eventually_ge_atTop N)).exists
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ge
  rw [add_comm N k, pow_add, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero N s0.ne')] at hm
  exact not_le_of_gt hm (b k)

/-- The standard running witness implies the qualitative test.
No phase, rate or nonzero limit is needed by the converse use of the test. -/
theorem of_log {a : ℕ → ℂ} {b : ℂ} (hb : b ≠ 0)
    (h : Tendsto (fun m : ℕ => ((m : ℂ) ^ 2) * a m) atTop (𝓝 b)) : Slow a := by
  constructor
  · have p : Tendsto (fun m : ℕ => (m : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
    have t := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp p)
    rw [Complex.ofReal_zero] at t
    have u := t.mul h
    rw [zero_mul] at u
    refine u.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Function.comp_apply,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne')), one_mul]
  · intro C σ s0 s1
    by_contra h'
    rw [not_frequently] at h'
    have t := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := σ)
      (by rwa [abs_of_pos s0])).const_mul C
    rw [mul_zero] at t
    apply hb
    refine tendsto_nhds_unique h (squeeze_zero_norm' ?_ t)
    filter_upwards [h'] with m hm
    rw [norm_mul,norm_pow,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (not_lt.mp hm) (sq_nonneg _)).trans_eq (by ring)

end SectorGap.Probe

#print axioms SectorGap.Probe.seen_iff
#print axioms SectorGap.Probe.Slow.tail
#print axioms SectorGap.Probe.of_log
