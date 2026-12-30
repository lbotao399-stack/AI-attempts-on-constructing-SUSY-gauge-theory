import XuGap.CommonLate
import LatticeDag.CompactDefs

/-!
# A convergent subsequence from the two bounds

`selection_of_bounds` comes from upstream's `compactness_late` (#1741). It gives periods and cutoffs along which all correlation functions converge.

`FixedPeriodBound` is `LateBounds`, clause for clause. `LimitBound` bounds the limits only if the correlations converge for **all**
admissible test functions; `ReadingBounds` bounds each single limit that exists. So `LimitBound` asks less, and it does not give
`ReadingBounds` by unfolding. The step between them is `finite_cover`: finitely many of upstream's cells contain all admissible
test functions with given `ρ`, `ε`. So past one period all of them converge, and `LimitBound` applies.
-/

noncomputable section
open Filter Topology GoT LatticeGap XuGap.CommonOS

namespace LatticeDag
namespace Late

/-- The cell with the cuts `m/M < (m+1)/M`. -/
def cell {k : ℕ} (n M : ℕ) (hM : 0 < M) (m : Fin k × Fin k → ℤ) : Cell k :=
  ⟨(n, fun t => ((m t : ℚ) / M, ((m t : ℚ) + 1) / M)), fun t => by
    have : (0 : ℚ) < M := by exact_mod_cast hM
    exact div_lt_div_of_pos_right (lt_add_one _) this⟩

/-- A cut between two sets of times in `[-n, n]` at distance `ε ≥ 2/M`, from finitely many. -/
theorem cut {A B : Set E4} (hA : IsCompact A) {n M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 2 / (M : ℝ) ≤ ε)
    (bA : ∀ x ∈ A, |x 0| ≤ n) (bB : ∀ y ∈ B, |y 0| ≤ n) (h : ∀ x ∈ A, ∀ y ∈ B, x 0 + ε ≤ y 0) :
    ∃ m ∈ Finset.Icc (-(n * M + 1 : ℤ)) (n * M + 1), (∀ x ∈ A, x 0 ≤ (m : ℝ) / M) ∧ ∀ y ∈ B, ((m : ℝ) + 1) / M ≤ y 0 := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have nM : (0 : ℤ) ≤ n * M := by positivity
  rcases A.eq_empty_or_nonempty with rfl | ne
  · refine ⟨-(n * M + 1 : ℤ), Finset.mem_Icc.2 ⟨le_rfl, by linarith⟩, by simp, fun y hy => ?_⟩
    rw [div_le_iff₀ M0]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (abs_le.1 (bB y hy)).1 M0.le]
  · obtain ⟨x, hx, mx⟩ := hA.exists_isMaxOn ne (f := fun x : E4 => x 0) (by fun_prop)
    have bx := abs_le.1 (bA x hx)
    have c1 := Int.le_ceil (x 0 * M)
    have c2 := Int.ceil_lt_add_one (x 0 * M)
    have b1 := mul_le_mul_of_nonneg_right bx.1 M0.le
    have b2 := mul_le_mul_of_nonneg_right bx.2 M0.le
    refine ⟨⌈x 0 * M⌉, Finset.mem_Icc.2 ⟨?_, ?_⟩, fun z hz => ?_, fun y hy => ?_⟩
    · have : ((-(n * M + 1 : ℤ) : ℤ) : ℝ) ≤ ⌈x 0 * M⌉ := by push_cast; linarith
      exact_mod_cast this
    · exact Int.ceil_le.2 (by push_cast; linarith)
    · exact (mx hz).trans ((le_div_iff₀ M0).2 c1)
    · rw [div_le_iff₀ M0]
      have e1 := mul_le_mul_of_nonneg_right (h x hx y hy) M0.le
      have e2 := mul_le_mul_of_nonneg_right hε M0.le
      rw [div_mul_cancel₀ _ M0.ne'] at e2
      linarith

/-- Finitely many cells contain all admissible test functions. -/
theorem finite_cover (k : ℕ) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (J : Type) (_ : Finite J) (p : J → Cell k),
    ∀ f : Fin k → Test, Adm ρ ε f → ∃ j, Fits (slab (p j)) f := by
  obtain ⟨n, hn⟩ := exists_nat_ge ρ
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  have M0 : (0 : ℝ) < M := (by positivity : (0 : ℝ) < 2 / ε).trans hM
  have M1 : 0 < M := by exact_mod_cast M0
  have hd : 2 / (M : ℝ) ≤ ε := by rw [div_le_iff₀ M0]; rw [div_lt_iff₀ hε] at hM; linarith
  refine ⟨Fin k × Fin k → Finset.Icc (-(n * M + 1 : ℤ)) (n * M + 1), inferInstance, fun m => cell n M M1 fun t => m t, fun f hf => ?_⟩
  have ball : ∀ j, tsupport (f j) ⊆ Metric.closedBall 0 (n : ℝ) := fun j => (hf.1 j).trans (Metric.closedBall_subset_closedBall hn)
  have ab : ∀ j, ∀ x ∈ tsupport (f j), |x 0| ≤ n := fun j x hx =>
    (PiLp.norm_apply_le x 0).trans (mem_closedBall_zero_iff.1 (ball j hx))
  have co : ∀ j, IsCompact (tsupport (f j)) := fun j => (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hf.1 j)
  have nM : (0 : ℤ) ≤ n * M := by positivity
  have h : ∀ t : Fin k × Fin k, ∃ m : Finset.Icc (-(n * M + 1 : ℤ)) (n * M + 1), t.1 < t.2 →
      (∀ x ∈ tsupport (f t.1), x 0 ≤ ((m : ℤ) : ℝ) / M) ∧ ∀ y ∈ tsupport (f t.2), (((m : ℤ) : ℝ) + 1) / M ≤ y 0 := by
    intro t
    by_cases ht : t.1 < t.2
    · obtain ⟨m, hm, h⟩ := cut (co t.1) M1 hd (ab _) (ab _) (hf.2 _ _ ht)
      exact ⟨⟨m, hm⟩, fun _ => h⟩
    · exact ⟨⟨0, Finset.mem_Icc.2 ⟨by linarith, by linarith⟩⟩, fun h => (ht h).elim⟩
  choose m hm using h
  refine ⟨m, fun i x hx => ⟨⟨ball i hx, ?_⟩, ?_⟩⟩
  · refine Set.mem_iInter.2 fun j => Set.mem_iInter.2 fun hij => ?_
    have := (hm (i, j) hij).1 x hx
    simpa [cell] using this
  · refine Set.mem_iInter.2 fun j => Set.mem_iInter.2 fun hji => ?_
    have := (hm (j, i) hji).2 x hx
    simpa [cell] using this

theorem lateBounds {tr : Trajectory} {R : Renormalization tr} (h : FixedPeriodBound R) : LateBounds R := h

theorem readingBounds {tr : Trajectory} {R : Renormalization tr} (h : LimitBound R) {c : ℕ → ℕ} (hc : StrictMono c)
    (hl : LateLimits R c) : ReadingBounds R c := by
  intro k V ρ ε hε
  obtain ⟨A, s, h⟩ := h k V ρ ε hε
  obtain ⟨J, _, p, hp⟩ := finite_cover k ρ hε
  refine ⟨A, s, ?_⟩
  filter_upwards [h, eventually_all.2 fun j => hl k V (p j)] with i h1 h2 f hf z hz
  have h3 : ∀ g, Adm ρ ε g → Tendsto (fun N => R.corr i (c N) V g) atTop (𝓝 (box (correlations R) c i k V g)) := fun g hg => by
    obtain ⟨j, hj⟩ := hp g hg
    exact h2 j g hj
  rw [tendsto_nhds_unique hz (h3 f hf)]
  exact h1 c hc _ h3 f hf

end Late

/-- **C1 from the two bounds.** First the cutoffs are chosen, then the periods. -/
theorem selection_of_bounds {tr : Trajectory} (R : Renormalization tr) (hF : FixedPeriodBound R) (hL : LimitBound R) :
    Nonempty (Selection R) :=
  compactness_late R (Late.lateBounds hF) fun _ hc hl => Late.readingBounds hL hc hl

/-- Node C1. -/
theorem compactness : Compactness := fun _ R h => selection_of_bounds R (fixed_of_bounds h) (limit_of_bounds h)

end LatticeDag
