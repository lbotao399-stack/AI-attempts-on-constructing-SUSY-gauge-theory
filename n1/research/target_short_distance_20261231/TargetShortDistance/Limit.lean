import TargetReconstruction.Statements.AverageInputs

/-! A fixed reflected distance is chosen only after the accuracy has been specified. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {w : ℕ → Word V} {a : ℂ}

/-- The distance index and the cutoff are independent limits.
The real upper error can depend on the distance. -/
structure Comparison (o : Ops V) (G : Points V) (w : ℕ → Word V) (a : ℂ) : Prop where
  mean : Tendsto (fun n => value G (w n)) atTop (𝓝 a)
  heat : ∃ L : ℕ → ℝ, Tendsto L atTop (𝓝 (‖a‖ ^ 2)) ∧
    ∀ k, ∃ u : ℕ → Word V, (∀ᶠ n in atTop, Doubled o (w n) (u n)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, (value G (u n)).re ≤ L k + ε

theorem Comparison.settles (h : Comparison o G w a) : Settles o G w a := by
  refine ⟨h.mean, ?_⟩
  intro ε hp
  obtain ⟨L,l,c⟩ := h.heat
  obtain ⟨k,hk⟩ := (l.eventually (gt_mem_nhds
    (lt_add_of_pos_right (‖a‖^2) (half_pos hp)))).exists
  obtain ⟨u,d,k'⟩ := c k
  filter_upwards [d,k' (ε/2) (half_pos hp)] with n hn e
  exact ⟨u n,hn,by linarith⟩

/-- Allow a different decaying error at each fixed separation. -/
theorem compare {u : ℕ → ℕ → Word V} {L : ℕ → ℝ} {b : ℕ → ℕ → ℝ}
    (m : Tendsto (fun n => value G (w n)) atTop (𝓝 a))
    (l : Tendsto L atTop (𝓝 (‖a‖ ^ 2)))
    (d : ∀ k, ∀ᶠ n in atTop, Doubled o (w n) (u k n))
    (z : ∀ k, Tendsto (b k) atTop (𝓝 0))
    (c : ∀ k, ∀ᶠ n in atTop, (value G (u k n)).re ≤ L k + b k n) :
    Settles o G w a := by
  apply Comparison.settles
  refine ⟨m,L,l,fun k => ⟨u k,d k,fun ε hp => ?_⟩⟩
  filter_upwards [c k,(z k).eventually (gt_mem_nhds hp)] with n e he
  exact e.trans (add_le_add_right he.le _)

end
end TargetReconstruction.ShortTest
