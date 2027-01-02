import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Closed cone and compact-support limit lemmas for the actual article's Step 18.
The native wrapper uses `Paper.latticeCorrelation`, not a new lattice. -/
namespace Paper.Step18Core
open Filter
open scoped Topology ComplexConjugate

abbrev PositiveReal (z : ℂ) : Prop := ∃ r : ℝ, 0 ≤ r ∧ z = (r : ℂ)

theorem closed_positive : IsClosed {z : ℂ | PositiveReal z} := by
  have h : IsClosed ((fun r : ℝ => (r : ℂ)) '' Set.Ici 0) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  convert h using 1
  ext z
  constructor
  · rintro ⟨r, hr, hz⟩
    exact ⟨r, hr, hz.symm⟩
  · rintro ⟨r, hr, hz⟩
    exact ⟨r, hr, hz.symm⟩

/-- Approximation by real nonnegative forms, even if it is only frequent, suffices. -/
theorem approximate_positive {F : ℕ → ℂ} {z : ℂ}
    (lim : Tendsto F atTop (𝓝 z))
    (h : ∀ ε > 0, ∃ᶠ n in atTop, ∃ r : ℝ, 0 ≤ r ∧ ‖F n - r‖ ≤ ε) : PositiveReal z := by
  change z ∈ {z : ℂ | PositiveReal z}
  rw [← closed_positive.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, ⟨r, hr, hn⟩, hl⟩ := ((h (ε/2) (half_pos hε)).and_eventually
    (Metric.tendsto_nhds.1 lim (ε/2) (half_pos hε))).exists
  refine ⟨r, ⟨r, hr, rfl⟩, ?_⟩
  rw [dist_comm] at hl
  exact (dist_triangle _ _ _).trans_lt (by rw [Complex.dist_eq (F n)]; linarith)

/-- Entrywise convergence permits the same finite family and coefficients in both limits. -/
def gram {m : ℕ} (c : Fin m → ℂ) (M : Fin m → Fin m → ℂ) : ℂ :=
  ∑ i, ∑ j, conj (c i) * c j * M i j

theorem gram_limit {m : ℕ} (c : Fin m → ℂ) (M : ℕ → Fin m → Fin m → ℂ)
    (L : Fin m → Fin m → ℂ) (h : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 (L i j))) :
    Tendsto (fun n => gram c (M n)) atTop (𝓝 (gram c L)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h i j).const_mul _

theorem fixed_period {m : ℕ} (c : Fin m → ℂ) (M : ℕ → Fin m → Fin m → ℂ)
    (L : Fin m → Fin m → ℂ) (h : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 (L i j)))
    (approx : ∀ ε > 0, ∃ᶠ n in atTop, ∃ r : ℝ, 0 ≤ r ∧ ‖gram c (M n) - r‖ ≤ ε) :
    PositiveReal (gram c L) := approximate_positive (gram_limit c M L h) approx

theorem period_limit {m : ℕ} (c : Fin m → ℂ) (M : ℕ → Fin m → Fin m → ℂ)
    (L : Fin m → Fin m → ℂ) (h : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 (L i j)))
    (positive : ∀ᶠ n in atTop, PositiveReal (gram c (M n))) : PositiveReal (gram c L) :=
  closed_positive.mem_of_tendsto (gram_limit c M L h) positive

/-- A fixed compact negative-half family lies strictly between both reflecting planes at all late periods. -/
theorem eventual_half (d : ℕ → ℝ) (hd : Tendsto d atTop atTop)
    {P : Type} [TopologicalSpace P] (coord : P → ℝ) (hc : Continuous coord) (K : Set P)
    (hK : IsCompact K) (negative : ∀ x ∈ K, coord x < 0) :
    ∀ᶠ p in atTop, ∀ x ∈ K, -(d p / 2) < coord x ∧ coord x < 0 := by
  by_cases hk : K.Nonempty
  · obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hk (f := coord) hc.continuousOn
    filter_upwards [hd.eventually_gt_atTop (-2 * coord a)] with p hp
    intro x hx
    have hax : coord a ≤ coord x := hmin hx
    exact ⟨by linarith, negative x hx⟩
  · exact Filter.Eventually.of_forall fun p x hx => (hk ⟨x,hx⟩).elim

end Paper.Step18Core
#print axioms Paper.Step18Core.fixed_period
#print axioms Paper.Step18Core.period_limit
#print axioms Paper.Step18Core.eventual_half
