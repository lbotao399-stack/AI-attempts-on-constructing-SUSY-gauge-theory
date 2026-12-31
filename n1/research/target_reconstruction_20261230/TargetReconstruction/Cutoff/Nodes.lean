import TargetReconstruction.Statements.Cutoff

/-!
# `FirstFromCutoff`: the parts of the proof

The step from the vectors of the grids to all vectors. `SlotNode` is Banach-Steinhaus for the test functions with support in one closed set. `WordsNode` applies it to one slot of a word after the other.
`NearNode` takes the nearest vector of the grid. No bound uniform in the cutoff is a hypothesis.
-/

namespace TargetReconstruction
open Filter Paper
open scoped Topology SchwartzMap
noncomputable section

/-- Functionals that converge at each test function with support in `K` are equicontinuous on these test functions. -/
def SlotNode : Prop :=
  ∀ (K : Set Space), IsClosed K → ∀ T : ℕ → Test →L[ℂ] ℂ, (∀ f : Test, tsupport f ⊆ K → ∃ z, Tendsto (fun n => T n f) atTop (𝓝 z)) →
    ∀ (g : ℕ → Test) (f : Test), (∀ᶠ n in atTop, tsupport (g n) ⊆ K) → tsupport f ⊆ K → Tendsto g atTop (𝓝 f) → Tendsto (fun n => T n (g n) - T n f) atTop (𝓝 0)

/-- If the values of all words with supports in the `K j` converge, then test functions which move with the cutoff can be replaced by their limits. -/
def WordsNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (F : Cutoffs V), (∀ n v x y, Continuous fun f : Test => F.E n (x * F.Φ n v f * y)) →
    ∀ (k : ℕ) (v : Fin k → V) (K : Fin k → Set Space), (∀ j, IsClosed (K j)) →
    (∀ h : Fin k → Test, (∀ j, tsupport (h j) ⊆ K j) → ∃ z, Tendsto (fun n => F.value n (List.ofFn fun j => (v j, h j))) atTop (𝓝 z)) →
    ∀ (g : ℕ → Fin k → Test) (f : Fin k → Test), (∀ᶠ n in atTop, ∀ j, tsupport (g n j) ⊆ K j) → (∀ j, tsupport (f j) ⊆ K j) → (∀ j, Tendsto (fun n => g n j) atTop (𝓝 (f j))) →
      Tendsto (fun n => F.value n (List.ofFn fun j => (v j, g n j)) - F.value n (List.ofFn fun j => (v j, f j))) atTop (𝓝 0)

/-- `f'` is `f`, moved by `b`. The functions `g n` are `f`, moved by vectors of the grids that tend to `b`. All of them stay in closed sets `K j`, and words with supports in these sets are separate. -/
def NearNode : Prop :=
  ∀ (V : Type) (d : ℝ) (a : ℕ → ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) → ∀ (b : Space) (k : ℕ) (v : Fin k → V) (f f' : Fin k → Test),
    Separate d (List.ofFn fun j => (v j, f j)) → (∀ j, ∀ x : Space, f' j (x + b) = f j x) →
    ∃ (m : ℕ → Fin 4 → ℤ) (g : ℕ → Fin k → Test) (K : Fin k → Set Space), (∀ j, IsClosed (K j)) ∧
      (∀ n j, ∀ x : Space, g n j (x + a n • (WithLp.toLp 2 fun μ => (m n μ : ℝ) : Space)) = f j x) ∧
      (∀ᶠ n in atTop, ∀ j, tsupport (g n j) ⊆ K j) ∧ (∀ j, tsupport (f' j) ⊆ K j) ∧ (∀ j, Tendsto (fun n => g n j) atTop (𝓝 (f' j))) ∧
      ∀ h : Fin k → Test, (∀ j, tsupport (h j) ⊆ K j) → Separate d (List.ofFn fun j => (v j, h j))

end
end TargetReconstruction
