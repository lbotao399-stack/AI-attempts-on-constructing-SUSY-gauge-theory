import Paper.Target
import Paper.RetainedCumulants

/-!
# The ordered partition expansion for the doubled target regulator

The word on every subset is evaluated by the literal `latticeCorrelation`
using the same `N, a, β, c, Z` as the full word. The position map, ordered
Grassmann product and denominator are unchanged, including at zero modes.
The block estimate below isolates the connected comparison still needed
for the weighted recursion in the Step 14 source-moment package.
-/

set_option autoImplicit false
noncomputable section
namespace Paper.OrderedCumulants
open Finset Filter
open scoped Topology

variable {k : ℕ} {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (l : Fin k → Field) (u : Fin k → Space → ℂ)

/-- The correlations of increasing subwords on the same finite lattice. -/
def moment (J : Finset (Fin k)) : ℂ :=
  subword (latticeCorrelation (N := N) a β c Z) l u J

/-- The signed expansion is exact before taking either limit. -/
theorem lattice_expand (hk : 0 < k) :
    latticeCorrelation (N := N) a β c Z l (fun x => ∏ i, u i (x i)) =
      ∑ π : Finpartition (univ : Finset (Fin k)), sign (fun i => (l i).fermionic) π *
        ∏ J ∈ π.parts, connected (fun i => (l i).fermionic) (moment (N := N) a β c Z l u) J := by
  exact subword_expand (latticeCorrelation (N := N) a β c Z) l u (fun i => (l i).fermionic) hk

/-- The exact last two conjuncts of the weighted product expansion, with
the block majorant instantiated by `fun J => ‖Y.G lvl J‖`. The empty word
also obeys the bound without using positivity (Lean division is total). -/
theorem lattice_expansion_bound (w : Finset (Fin k) → ℝ) (C : ℝ)
    (hw : ∀ J : Finset (Fin k), J.Nonempty → 0 ≤ w J)
    (hc : ∀ J : Finset (Fin k), J.Nonempty →
      ‖connected (fun i => (l i).fermionic) (moment (N := N) a β c Z l u) J‖ ≤ C * w J) :
    ∃ f : Finpartition (univ : Finset (Fin k)) → ℂ,
      latticeCorrelation (N := N) a β c Z l (fun x => ∏ i, u i (x i)) = ∑ π, f π ∧
      ∀ π, ‖f π‖ ≤ (max 1 C) ^ k * ∏ J ∈ π.parts, w J := by
  refine subword_bound (latticeCorrelation (N := N) a β c Z) l u
    (fun i => (l i).fermionic) w C hw hc ?_
  intro he
  subst k
  have hh : latticeCorrelation (N := N) a β c Z l (fun x => ∏ i, u i (x i)) =
      latticeIntegral (N := N) β c (fun _ => 1) / latticeIntegral (N := N) β c (fun _ => 1) := by
    simp [latticeCorrelation, expectation]
  rw [hh]
  by_cases hz : latticeIntegral (N := N) β c (fun _ => 1) = 0
  · simp [hz]
  · simp [div_self hz]

/-- Conditional removal of the retained level for a product on a single
array. The same reading can be applied to the sequence of cutoff limits
for the volume step, via `all_moments`. -/
theorem lattice_limit (hk : 0 < k)
    (N' : ℕ → ℕ+) (a' β' : ℕ → ℝ) (Z' : ℕ → Matrix Field Field ℂ)
    (b : ℕ → ℝ) (hb : ∀ s, 0 < b s) (hm : Antitone b)
    (hs : Summable fun s => b s ^ 17) (hz : Tendsto b atTop (𝓝 0))
    (h : ∀ I : Finset (Fin k), I.Nonempty →
      ∃ (C : ℝ) (B : ℕ → ℕ → ℂ), 0 ≤ C ∧ (∀ t, CauchySeq (B t)) ∧
        ∀ t, ∀ᶠ n in atTop, ∃ (D : Finset ℕ) (R : ℕ → ℂ),
          connected (fun i => (l i).fermionic)
            (moment (N := N' n) (a' n) (β' n) c (Z' n) l u) I - B t n = ∑ s ∈ D, R s ∧
          ∀ s ∈ D, ‖R s‖ ≤ C * b s ^ 18 * (if s ≤ t then b t / b s else 1)) :
    ∃ z, Tendsto (fun n => latticeCorrelation (N := N' n) (a' n) (β' n) c (Z' n) l
      (fun x => ∏ i, u i (x i))) atTop (𝓝 z) := by
  obtain ⟨L, hL⟩ := all_moments (fun i => (l i).fermionic)
    (fun n => moment (N := N' n) (a' n) (β' n) c (Z' n) l u) b hb hm hs hz h
  refine ⟨L univ, ?_⟩
  simpa only [moment, subword_univ] using (hL univ ⟨⟨0,hk⟩, mem_univ _⟩)

end Paper.OrderedCumulants
