-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonLimitUniqueness
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YangMills Filter MeasureTheory Finset
open scoped Topology

/-- The full mesh limit on each suitable volume yields one increasing
    cutoff threshold for an entire countable list of smeared words. The
    original volume order is retained, and every faster mesh realizes all
    the prescribed continuum moments simultaneously. -/
theorem public_wilson_diagonal {g : GaugeGroup} (C : WilsonFamily g)
    {p : ℕ → ℕ} {K : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ}
    (limit : C.Converges p K) (n : ℕ → ℕ) (v : ∀ j, Fin (n j) → C.Token)
    (t : ∀ j, WilsonFamily.SeparatedTest (n j)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ M : ℕ → ℕ, (∀ᶠ k in atTop, N k ≤ M k) →
      ∀ j, Tendsto (fun k => C.smear (M k) (p k) (v j) (t j)) atTop
        (𝓝 (∫ x, t j x * K (v j) x)) := by
  classical
  choose row mesh vol using fun j => (limit (n j) (v j) (t j)).2
  have thresholds (k : ℕ) : ∃ b : ℕ, ∀ m ≥ b, ∀ j ∈ range (k+1), C.suitable (p k) (t j) →
      dist (C.smear m (p k) (v j) (t j)) (row j (p k)) < 1/((k:ℝ)+1) := by
    apply eventually_atTop.mp
    apply (eventually_all_finset _).mpr
    intro j _
    by_cases good : C.suitable (p k) (t j)
    · exact (Metric.tendsto_nhds.mp (mesh j _ good) _ (by positivity)).mono fun _ step _ => step
    exact Eventually.of_forall fun _ hj => (good hj).elim
  choose b bounds using thresholds
  let N : ℕ → ℕ := Nat.rec (b 0) (fun k prev => max (b (k+1)) (prev+1))
  have strict : StrictMono N := strictMono_nat_of_lt_succ fun k =>
    (Nat.lt_succ_self (N k)).trans_le (le_max_right ..)
  have floor (k : ℕ) : b k ≤ N k := by cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left ..
  refine ⟨N,strict,?_⟩
  intro M fast j
  rw [Metric.tendsto_nhds]
  intro ε hε
  have price : ∀ᶠ k : ℕ in atTop, (1:ℝ)/((k:ℝ)+1) < ε/2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [fast,eventually_ge_atTop j,(limit (n j) (v j) (t j)).1,price,
      Metric.tendsto_nhds.mp (vol j) (ε/2) (half_pos hε)] with k hk hj good eps rowClose
  have diff := bounds k (M k) ((floor k).trans hk) j (mem_range.mpr (by omega)) good
  exact (dist_triangle _ (row j (p k)) _).trans_lt ((add_lt_add (diff.trans eps) rowClose).trans_eq
    (add_halves ε))

end OctoberRecovery
#print axioms OctoberRecovery.public_wilson_diagonal
