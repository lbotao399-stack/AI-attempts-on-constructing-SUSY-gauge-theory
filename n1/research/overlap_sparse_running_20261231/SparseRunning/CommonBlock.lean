import SparseRunning.OrderedLimits

/-! Choose one finite scale block before choosing the period and cutoff. The two frequent quantifiers see the entire block. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

def LowTests (d : ℕ) (b : ℕ → ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m ≥ M, ∃ᶠ i in atTop, ∃ᶠ N in atTop,
    ∀ j : Fin d, ‖b (m+j.val) i N‖ < ε

variable {b : ℕ → ℕ → ℕ → ℂ} {a : ℕ → ℂ} {d : ℕ}

theorem low_tests (p : Successive b a) (h : Blocks d a) : LowTests d b := by
  obtain ⟨q,t,v⟩ := h
  intro ε e M
  have c : ∀ᶠ n in atTop, ∀ j : Fin d, ‖a (q n+j.val)‖ < ε := by
    refine eventually_all.mpr fun j => ?_
    exact (v _ j.isLt).norm.eventually (gt_mem_nhds (by simpa using e))
  obtain ⟨n,hM,hn⟩ := ((t.eventually (eventually_ge_atTop M)).and c).exists
  have all : ∀ᶠ i in atTop, ∀ j : Fin d, ∀ᶠ N in atTop, ‖b (q n+j.val) i N‖ < ε :=
    eventually_all.mpr fun j => lift_open p _ (s := {x | ‖x‖ < ε})
      (isOpen_lt continuous_norm continuous_const) (hn j)
  exact ⟨q n,hM,(all.mono fun _ hi => (eventually_all.mpr hi).frequently).frequently⟩

theorem recover_blocks (p : Successive b a) (h : LowTests d b) : Blocks d a := by
  have v (k : ℕ) := h (1 / ((k:ℝ)+1)) (by positivity) k
  choose q hq w using v
  refine ⟨q,tendsto_atTop_mono (f := id) hq tendsto_id,fun j hj => ?_⟩
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat)
  intro k
  apply upper_limit p
  exact (w k).mono fun i u => u.mono fun _ e => e ⟨j,hj⟩

end SparseRunning

#print axioms SparseRunning.low_tests
#print axioms SparseRunning.recover_blocks
