import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quantitative two-current test
At fixed normalization of the first structure, a single complex mixing
coefficient must work for every probe. A fit with a separate coefficient for
each probe can miss a nonzero obstruction even when all individual fits are exact.
-/
namespace Paper.WardMixing
open Filter
open scoped Topology
noncomputable section
variable {ι : Type*}

/-- Necessary conditions for a common fit of accuracy ε. The first clause
keeps the information lost by all minors when the second column vanishes. -/
def Tests (A B : ι → ℂ) (z : ℂ) (ε : ℝ) : Prop :=
  (∀ p, B p = 0 → ‖z * A p‖ ≤ ε) ∧
  ∀ p q, ‖z * (A p * B q - A q * B p)‖ ≤ ε * (‖B p‖ + ‖B q‖)

theorem necessary {A B : ι → ℂ} {z y : ℂ} {ε : ℝ}
    (fit : ∀ p, ‖z * A p + y * B p‖ ≤ ε) : Tests A B z ε := by
  constructor
  · intro p h
    simpa only [h, mul_zero, add_zero] using fit p
  intro p q
  rw [show z * (A p * B q - A q * B p) =
    (z*A p + y*B p)*B q - (z*A q + y*B q)*B p by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ε * ‖B q‖ + ε * ‖B p‖ := add_le_add
      (mul_le_mul_of_nonneg_right (fit p) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (fit q) (norm_nonneg _))
    _ = _ := by ring

/-- A pivot of greatest response. No lower bound on its magnitude is used. -/
theorem pivot {A B : ι → ℂ} {z : ℂ} {ε : ℝ} (he : 0 ≤ ε) (h : Tests A B z ε)
    (q : ι) (hq : ∀ p, ‖B p‖ ≤ ‖B q‖) :
    ∀ p, ‖z * A p + (-(z * A q) / B q) * B p‖ ≤ 2 * ε := by
  intro p
  by_cases b : B q = 0
  · have hp : B p = 0 := norm_le_zero_iff.mp (by simpa [b] using hq p)
    rw [hp, mul_zero, add_zero]
    exact (h.1 p hp).trans (by linarith)
  have e : z * A p + (-(z * A q) / B q) * B p =
      z * (A p * B q - A q * B p) / B q := by field_simp; ring
  rw [e, norm_div, div_le_iff₀ (norm_pos_iff.mpr b)]
  exact (h.2 p q).trans (by nlinarith [mul_le_mul_of_nonneg_left (hq p) he])

theorem sufficient [Fintype ι] {A B : ι → ℂ} {z : ℂ} {ε : ℝ} (he : 0 ≤ ε)
    (h : Tests A B z ε) : ∃ y : ℂ, ∀ p, ‖z * A p + y * B p‖ ≤ 2 * ε := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι => exact ⟨0, fun p => (hι.false p).elim⟩
  | inr hι =>
    obtain ⟨q, _, hq⟩ := Finset.exists_max_image Finset.univ (fun i => ‖B i‖) Finset.univ_nonempty
    exact ⟨_, pivot he h q (fun p => hq p (Finset.mem_univ _))⟩

/-- The family may grow with the cutoff. The same y n must work for all
probes at n. The error is absolute and uniform over that specified family. -/
theorem vanishing {P : ℕ → Type*} [∀ n, Fintype (P n)]
    (A B : ∀ n, P n → ℂ) (z : ℕ → ℂ) :
    (∃ (y : ℕ → ℂ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
        ∀ n, 0 ≤ ε n ∧ ∀ p, ‖z n * A n p + y n * B n p‖ ≤ ε n) ↔
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 ≤ ε n ∧ Tests (A n) (B n) (z n) (ε n)) := by
  constructor
  · rintro ⟨y, ε, hε, h⟩
    exact ⟨ε, hε, fun n => ⟨(h n).1, necessary (h n).2⟩⟩
  rintro ⟨ε, hε, h⟩
  choose y hy using fun n => sufficient (h n).1 (h n).2
  exact ⟨y, fun n => 2 * ε n, by simpa using hε.const_mul 2,
    fun n => ⟨mul_nonneg (by norm_num) (h n).1, hy n⟩⟩

private theorem mul_bounded {u v : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 0))
    (hv : ∃ C : ℝ, ∀ᶠ n in atTop, ‖v n‖ ≤ C) :
    Tendsto (fun n => u n * v n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hv
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have lim : Tendsto (fun n => ‖u n‖ * C) atTop (𝓝 0) := by
    simpa using hu.norm.mul_const C
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ lim
  filter_upwards [hC] with n hn
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

/-- Pointwise version for an arbitrary, possibly uncountable set of fixed
profiles. One reference test must have a bounded inverse response, and each
ratio to that response must be bounded eventually. No uniformity in p is
needed. The fitted coefficient must tend to the prescribed value Y. -/
theorem pointwise (A B : ℕ → ι → ℂ) (z : ℕ → ℂ) (Y : ℂ) (q : ι)
    (nz : ∀ᶠ n in atTop, B n q ≠ 0)
    (inv : ∃ C : ℝ, ∀ᶠ n in atTop, ‖(B n q)⁻¹‖ ≤ C)
    (ratio : ∀ p, ∃ C : ℝ, ∀ᶠ n in atTop, ‖B n p / B n q‖ ≤ C) :
    (∃ y : ℕ → ℂ, Tendsto y atTop (𝓝 Y) ∧
      ∀ p, Tendsto (fun n => z n * A n p + y n * B n p) atTop (𝓝 0)) ↔
    Tendsto (fun n => -(z n * A n q) / B n q) atTop (𝓝 Y) ∧
      ∀ p, Tendsto (fun n => z n * (A n p * B n q - A n q * B n p) / B n q)
        atTop (𝓝 0) := by
  constructor
  · rintro ⟨y, hy, h⟩
    constructor
    · have t := hy.sub (mul_bounded (h q) inv)
      rw [sub_zero] at t
      refine t.congr' ?_
      filter_upwards [nz] with n hn
      rw [div_eq_mul_inv]
      field_simp
      ring
    · intro p
      have t := (h p).sub (mul_bounded (h q) (ratio p))
      rw [sub_zero] at t
      refine t.congr' ?_
      filter_upwards [nz] with n hn
      field_simp
      ring
  rintro ⟨hy, h⟩
  refine ⟨_, hy, fun p => (h p).congr' ?_⟩
  filter_upwards [nz] with n hn
  field_simp
  ring

/-- Regression: fitting one coefficient per probe can give a false positive,
even when the best common error is at least one. -/
theorem incompatible :
    (∀ p : Bool, ∃ y : ℂ, (if p then (1:ℂ) else -1) + y = 0) ∧
    (∀ (y : ℂ) (ε : ℝ), (∀ p : Bool, ‖(if p then (1:ℂ) else -1) + y‖ ≤ ε) → 1 ≤ ε) := by
  constructor
  · intro p
    exact ⟨_, add_neg_cancel _⟩
  intro y ε h
  have k := (necessary (A:=fun p : Bool => if p then (1:ℂ) else -1)
    (B:=fun _ => 1) (z:=1) (y:=y) (ε:=ε) (by simpa using h)).2 true false
  norm_num at k
  linarith

end
end Paper.WardMixing
