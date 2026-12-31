import SparseRunning.Probe

/-! Cofinal tests commute with strict inequalities with slack, in the specified order of the two limits. No simultaneous cutoff choice is needed. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

def Successive (b : ℕ → ℕ → ℕ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ m, ∃ y : ℕ → ℂ, (∀ᶠ i in atTop, Tendsto (b m i) atTop (𝓝 (y i))) ∧
    Tendsto y atTop (𝓝 (a m))

variable {b : ℕ → ℕ → ℕ → ℂ} {a : ℕ → ℂ}

theorem lift_open (p : Successive b a) (m : ℕ) {s : Set ℂ} (o : IsOpen s)
    (v : a m ∈ s) : ∀ᶠ i in atTop, ∀ᶠ N in atTop, b m i N ∈ s := by
  obtain ⟨y,e,t⟩ := p m
  filter_upwards [e,t.eventually (o.mem_nhds v)] with i h1 h2
  exact h1.eventually (o.mem_nhds h2)

theorem lower_limit (p : Successive b a) {m : ℕ} {t : ℝ}
    (h : ∃ᶠ i in atTop, ∃ᶠ N in atTop, t < ‖b m i N‖) : t ≤ ‖a m‖ := by
  by_contra! z
  have e := lift_open p m (s := {x | ‖x‖ < t}) (isOpen_lt continuous_norm continuous_const) z
  obtain ⟨i,u,v⟩ := (h.and_eventually e).exists
  obtain ⟨N,g,k⟩ := (u.and_eventually v).exists
  exact not_lt_of_ge (le_of_lt k) g

theorem upper_limit (p : Successive b a) {m : ℕ} {t : ℝ}
    (h : ∃ᶠ i in atTop, ∃ᶠ N in atTop, ‖b m i N‖ < t) : ‖a m‖ ≤ t := by
  by_contra! z
  have e := lift_open p m (s := {x | t < ‖x‖}) (isOpen_lt continuous_const continuous_norm) z
  obtain ⟨i,u,v⟩ := (h.and_eventually e).exists
  obtain ⟨N,g,k⟩ := (u.and_eventually v).exists
  exact not_lt_of_ge (le_of_lt k) g

end SparseRunning

#print axioms SparseRunning.lift_open
#print axioms SparseRunning.lower_limit
#print axioms SparseRunning.upper_limit
