-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonPointTest
import OctoberWilsonLimitDiagonal

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YangMills Filter MeasureTheory Metric
open scoped Topology

/-- Finite Wilson measurements approximate any prescribed sequence of separated
    configurations, arities, words and positive accuracies. First choose local
    tests, then a volume threshold at each point, then a mesh threshold on each
    such volume. Both cutoff schedules may be increased in the indicated order. -/
theorem public_wilson_moving_points {g : GaugeGroup} (C : WilsonFamily g)
    {p : ℕ → ℕ} {K : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ}
    (limit : C.Converges p K) (n : ℕ → ℕ) (v : ∀ j, Fin (n j) → C.Token)
    (x : ∀ j, Points (n j)) (sep : ∀ j, x j ∈ WilsonFamily.separated (n j))
    (cont : ∀ j, ContinuousOn (K (v j)) (WilsonFamily.separated (n j)))
    (r ε : ℕ → ℝ) (rad : ∀ j, 0 < r j) (err : ∀ j, 0 < ε j) :
    ∃ (t : ∀ j, WilsonFamily.SeparatedTest (n j)) (q : ℕ → ℕ), StrictMono q ∧
      (∀ j, tsupport (t j) ⊆ ball (x j) (r j) ∧ (∀ y, 0 ≤ (t j y).re ∧ (t j y).im = 0) ∧
        (∫ y, t j y) = 1) ∧
      ∀ j k, q j ≤ k → ∃ N : ℕ, ∀ m ≥ N,
        dist (C.smear m (p k) (v j) (t j)) (K (v j) (x j)) < ε j := by
  choose t support nonneg norm near using fun j =>
    public_wilson_point_test (cont j) (sep j) (rad j) (half_pos (err j))
  choose row mesh volumeLimit using fun j => (limit (n j) (v j) (t j)).2
  have volumes (j : ℕ) : ∀ᶠ k in atTop, C.suitable (p k) (t j) ∧
      dist (row j (p k)) (∫ y, t j y * K (v j) y) < (ε j/2)/2 :=
    ((limit (n j) (v j) (t j)).1).and
      (Metric.tendsto_nhds.mp (volumeLimit j) _ (half_pos (half_pos (err j))))
  choose b bounds using fun j => eventually_atTop.mp (volumes j)
  let q : ℕ → ℕ := Nat.rec (b 0) (fun j prev => max (b (j+1)) (prev+1))
  have strict : StrictMono q := strictMono_nat_of_lt_succ fun j =>
    (Nat.lt_succ_self (q j)).trans_le (le_max_right ..)
  have floor (j : ℕ) : b j ≤ q j := by cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_left ..
  refine ⟨t,q,strict,fun j => ⟨support j,nonneg j,norm j⟩,?_⟩
  intro j k hk
  obtain ⟨good,outer⟩ := bounds j k ((floor j).trans hk)
  apply eventually_atTop.mp
  filter_upwards [Metric.tendsto_nhds.mp (mesh j _ good) _ (half_pos (half_pos (err j)))] with m inner
  calc
    _ ≤ dist _ (row j (p k)) + (dist (row j (p k)) (∫ y, t j y * K (v j) y) +
          dist (∫ y, t j y * K (v j) y) _) :=
      (dist_triangle _ (row j (p k)) _).trans (add_le_add le_rfl (dist_triangle ..))
    _ < _ := by linarith [near j]

end OctoberRecovery
#print axioms OctoberRecovery.public_wilson_moving_points
