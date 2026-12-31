import SparseRunning.OrderedLimits

/-! The lower witnesses may use a different scale and different cofinal sets for each requested rate. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

def HighTests (b : ℕ → ℕ → ℕ → ℂ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ C : ℝ, 0 < C → ∃ m : ℕ, ∃ᶠ i in atTop, ∃ᶠ N in atTop,
    C * ρ ^ m < ‖b m i N‖

variable {b : ℕ → ℕ → ℕ → ℂ} {a : ℕ → ℂ}

theorem high_iff (p : Successive b a) : HighTests b ↔ ¬ Small a := by
  constructor
  · rintro h ⟨C,ρ,s,t,u⟩
    have c := Small.nonneg u
    obtain ⟨m,hm⟩ := h ρ s t (C+1) (by positivity)
    have k := (lower_limit p hm).trans (u m)
    exact (not_lt_of_ge k) (mul_lt_mul_of_pos_right (by linarith) (pow_pos s m))
  · intro h ρ s t C _
    have v : ∃ m : ℕ, C * ρ ^ m < ‖a m‖ := by
      by_contra! z
      exact h ⟨C,ρ,s,t,z⟩
    obtain ⟨m,k⟩ := v
    have u := lift_open p m (s := {x | C * ρ ^ m < ‖x‖}) (isOpen_lt continuous_const continuous_norm) k
    exact ⟨m,(u.mono fun _ r => r.frequently).frequently⟩

end SparseRunning

#print axioms SparseRunning.high_iff
