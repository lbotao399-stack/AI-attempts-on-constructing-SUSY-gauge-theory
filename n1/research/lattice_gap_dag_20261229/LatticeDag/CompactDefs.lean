import LatticeGap.Root

/-!
# Bounds at one period and bounds on limits

The notes do not give `Bounds` directly. They give two weaker facts, and these are enough for a convergent
subsequence:
* at each period a finite constant, which may grow with the period [OA Schedule limits §2 (1)];
* one constant for all periods, but only for the **limits** in the cutoff [OA Schedule limits §4 (8)].

Order of the argument: the first fact gives cutoffs that converge at every period; the second bounds these
limits; then the periods are chosen. `Bounds` is not used, so there is no circle.
-/

noncomputable section
open Filter Topology GoT LatticeGap

namespace LatticeDag

/-- The test functions have supports in one ball, one after the other in time, with distance `ε`. -/
def Adm {k : ℕ} (ρ ε : ℝ) (f : Fin k → Test) : Prop :=
  (∀ j, tsupport (f j) ⊆ Metric.closedBall 0 ρ) ∧
    ∀ j j', j < j' → ∀ x ∈ tsupport (f j), ∀ y ∈ tsupport (f j'), x 0 + ε ≤ y 0

/-- The product of one Schwartz seminorm of each test function. -/
def semi {k : ℕ} (s : Finset (ℕ × ℕ)) (f : Fin k → Test) : ℝ :=
  ∏ j, s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)

/-- **(a)** At each large period the correlation functions are bounded for all large cutoffs. The bound
may depend on the period. [OA Schedule limits §2 (1)] -/
def FixedPeriodBound {tr : Trajectory} (R : Renormalization tr) : Prop :=
  ∀ (k : ℕ) (V : Fin k → Label) (ρ ε : ℝ), 0 < ε → ∀ᶠ i in atTop,
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ᶠ N in atTop, ∀ f, Adm ρ ε f → ‖R.corr i N V f‖ ≤ C * semi s f

/-- **(b)** Limits in the cutoff at a fixed period have a bound that does not depend on the period.
[OA Schedule limits §4 (8)] -/
def LimitBound {tr : Trajectory} (R : Renormalization tr) : Prop :=
  ∀ (k : ℕ) (V : Fin k → Label) (ρ ε : ℝ), 0 < ε → ∃ (A : ℝ) (s : Finset (ℕ × ℕ)), ∀ᶠ i in atTop,
    ∀ c : ℕ → ℕ, StrictMono c → ∀ F : (Fin k → Test) → ℂ,
      (∀ f, Adm ρ ε f → Tendsto (fun N => R.corr i (c N) V f) atTop (𝓝 (F f))) →
        ∀ f, Adm ρ ε f → ‖F f‖ ≤ A * semi s f

/-- `Bounds` gives both. -/
theorem fixed_of_bounds {tr : Trajectory} {R : Renormalization tr} (h : Bounds R) : FixedPeriodBound R := by
  intro k V ρ ε hε
  obtain ⟨C, s, h⟩ := h k V ρ ε hε
  exact h.mono fun i hi => ⟨C, s, hi.mono fun N hN f hf => hN f hf.1 hf.2⟩

theorem limit_of_bounds {tr : Trajectory} {R : Renormalization tr} (h : Bounds R) : LimitBound R := by
  intro k V ρ ε hε
  obtain ⟨C, s, h⟩ := h k V ρ ε hε
  exact ⟨C, s, h.mono fun i hi c hc F hF f hf =>
    le_of_tendsto (hF f hf).norm ((hc.tendsto_atTop.eventually hi).mono fun N hN => hN f hf.1 hf.2)⟩

end LatticeDag
