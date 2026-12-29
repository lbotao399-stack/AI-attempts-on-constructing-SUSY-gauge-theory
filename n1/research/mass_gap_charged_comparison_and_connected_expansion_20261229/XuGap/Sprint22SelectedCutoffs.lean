import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Common selected depths and period-dependent onsets. The lower
bound is in the form supplied by eventual_depth_lower, with the period
index already restricted to the selected sequence. -/
noncomputable section
namespace XuGap.Sprint22
open Filter Real Finset
open scoped Topology

/-- A sufficient explicit cutoff threshold once the vacuum floor holds.
For 0 < ρ < 1 the left side of the hypothesis grows linearly in volume
and the right side grows linearly in the actual depth, not its index. -/
theorem safe_exponential_cutoff {ρ K P b V w : ℝ} {N : ℕ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hP : 0 ≤ P) (hbV : 0 ≤ b * V)
    (h : b * V + w ≤ (N : ℝ) * (-log ρ)) :
    (K + 2 * P * exp (b * V)) * ρ ^ N ≤ (K + 2 * P) * exp (-w) := by
  have h1 := one_le_exp hbV
  have h2 : exp (b * V) * ρ ^ N ≤ exp (-w) := by
    rw [← rpow_natCast, rpow_def_of_pos hρ, ← exp_add, exp_le_exp]
    linarith
  calc
    _ ≤ (K * exp (b * V) + 2 * P * exp (b * V)) * ρ ^ N :=
      mul_le_mul_of_nonneg_right (add_le_add (le_mul_of_one_le_right hK h1) le_rfl)
        (pow_nonneg hρ.le N)
    _ = (K + 2 * P) * (exp (b * V) * ρ ^ N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- A single strictly increasing index sequence retains every finite
prefix of period-specific onsets. Later indices are also admissible. -/
theorem prefix_selection (good : ℕ → ℕ → ℕ → Prop)
    (h : ∀ k i, ∀ᶠ j in atTop, good k i j) :
    ∃ pick : ℕ → ℕ, StrictMono pick ∧
      ∀ k i j, i ≤ k → pick k ≤ j → good k i j := by
  have threshold : ∀ k, ∃ a : ℕ, ∀ j ≥ a, ∀ i ∈ range (k + 1), good k i j := by
    intro k
    exact eventually_atTop.mp ((eventually_all_finset _).mpr (fun i _ => h k i))
  choose a ha using threshold
  let pick := fun k => (∑ i ∈ range (k + 1), a i) + k
  refine ⟨pick, strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro k
    unfold pick
    rw [sum_range_succ a (k + 1)]
    omega
  · intro k i j hi hj
    have hle : a k ≤ pick k := by
      unfold pick
      rw [sum_range_succ]
      omega
    exact ha k j (hle.trans hj) i (mem_range.mpr (by omega))

/-- The depth argument of D and ω is the actual N. No bound at a skipped
depth is used. V i is the volume of the i-th retained period. The
hypothesis on ω is precisely the finite-volume estimate at eligible
indices, for instance normalized_period_pair with ε = rate N. -/
theorem selected_cutoffs (D ω : ℕ → ℕ → ℂ) (V rate : ℕ → ℝ)
    (depth : ℕ → ℕ) (hd : StrictMono depth) (M b K P : ℝ)
    (hr : Tendsto rate atTop (𝓝 0))
    (floorD : ∀ i, ∀ᶠ j in atTop,
      exp ((M - b) * V i) / 2 ≤ ‖D i (depth j)‖)
    (estimate : ∀ i j, exp ((M - b) * V i) / 2 ≤ ‖D i (depth j)‖ →
      ‖ω i (depth j)‖ ≤ (K + 2 * P * exp (b * V i)) * rate (depth j)) :
    (∀ i, Tendsto (fun j => ω i (depth j)) atTop (𝓝 0)) ∧
    ∃ pick : ℕ → ℕ, StrictMono pick ∧ StrictMono (depth ∘ pick) ∧
      (∀ k i j, i ≤ k → pick k ≤ j →
        exp ((M - b) * V i) / 2 ≤ ‖D i (depth j)‖ ∧
        ‖ω i (depth j)‖ ≤ exp (-(k : ℝ))) ∧
      Tendsto (fun k => ω k (depth (pick k))) atTop (𝓝 0) := by
  have fixed : ∀ i, Tendsto (fun j => ω i (depth j)) atTop (𝓝 0) := by
    intro i
    refine squeeze_zero_norm' ((floorD i).mono (fun j hj => estimate i j hj)) ?_
    simpa only [mul_zero, Function.comp_def] using
      (hr.comp hd.tendsto_atTop).const_mul (K + 2 * P * exp (b * V i))
  let good := fun k i j : ℕ =>
    exp ((M - b) * V i) / 2 ≤ ‖D i (depth j)‖ ∧ ‖ω i (depth j)‖ ≤ exp (-(k : ℝ))
  have hg : ∀ k i, ∀ᶠ j in atTop, good k i j := by
    intro k i
    have hz := tendsto_zero_iff_norm_tendsto_zero.mp (fixed i)
    exact (floorD i).and (hz.eventually (ge_mem_nhds (exp_pos _)))
  obtain ⟨pick,hp,hgood⟩ := prefix_selection good hg
  refine ⟨fixed,pick,hp,hd.comp hp,hgood,?_⟩
  exact squeeze_zero_norm (fun k => (hgood k k (pick k) le_rfl le_rfl).2)
    (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)

end XuGap.Sprint22
end

#print axioms XuGap.Sprint22.safe_exponential_cutoff
#print axioms XuGap.Sprint22.prefix_selection
#print axioms XuGap.Sprint22.selected_cutoffs
