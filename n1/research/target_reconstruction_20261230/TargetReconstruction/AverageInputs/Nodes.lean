import TargetReconstruction.Statements.AverageInputs

/-! # The steps from the average to the interaction in the sectors -/

namespace TargetReconstruction.Average
open Complex MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The value of a word of smeared fields at Euclidean points, for the theory `T`. -/
def seenValue (T : Theory V) (w : Word V) : ℂ :=
  ∫ y : Fin w.length → Space, (∏ j, (w.get j).2 (y j)) * T.continued (fun j => (w.get j).1) (euclidean y)

/-- **Positivity in one theory.** The value of the doubled word is the square of the norm of a vector, and the value of the word is its product with the vacuum. -/
def SquareNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T → ∀ w m : Word V, Doubled o w m → ‖seenValue T w‖ ^ 2 ≤ (seenValue T m).re

/-- The mean over the sectors, for words. -/
def MeanNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Theory V) (hT : Wightman o T), Continues T G →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F → ∀ w : Word V, Decreasing w →
      Integrable (fun s => seenValue (F s) w) P ∧ ∫ s, seenValue (F s) w ∂P = value G w

/-- **The mean square.** Finitely many sequences of words whose values settle converge in almost every sector, along one subsequence. -/
def SettleNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Theory V) (hT : Wightman o T), Continues T G →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory V), Decomposes o T hT P F →
      ∀ (ι : Type) [Finite ι] (w : ι → ℕ → Word V) (a : ι → ℂ), (∀ i, Settles o G (w i) (a i)) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ s ∂P, ∀ i, Tendsto (fun n => seenValue (F s) (w i (φ n))) atTop (𝓝 (a i))

/-- The limit of the full two-point function is the limit of the connected one. -/
def LogarithmNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T → ∀ (j : (Field → ℂ) →ₗ[ℂ] V) (r : ℕ → ℝ) (f g : Test) (f' g' : ℕ → Test) (c : ℂ),
    (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) → Separated f g → (∀ x, f (flip x) = conj (g x)) → ∫ x, g x ≠ 0 → (∀ n x, f' n (r n • x) = f x) → (∀ n x, g' n (r n • x) = g x) → c ≠ 0 →
    Tendsto (fun n => seenValue T [((((r n)⁻¹ ^ 2 * Real.log (r n) ^ 2 : ℝ) : ℂ) • j (unit (.bilinear false)), f' n), (j (unit (.bilinear true)), g' n)]) atTop (𝓝 c) →
    LogarithmicPair (T.seen j)

/-- If the limits do not satisfy the rule of the pairings, some four components do not satisfy it. -/
def DefectNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (T : Theory V), Wightman o T → Regular T → ∀ (j : (Field → ℂ) →ₗ[ℂ] V)
    (v : ℕ → Fin 4 → Field → ℂ) (f : ℕ → Fin 4 → Test) (a : ℂ) (b : Fin 4 → Fin 4 → ℂ), (∀ n i l, v n i l ≠ 0 → l.fermionic) → (∀ n i k, i < k → Separated (f n i) (f n k)) →
    Tendsto (fun n => seenValue T (List.ofFn fun i => (j (v n i), f n i))) atTop (𝓝 a) →
    (∀ i k, i < k → Tendsto (fun n => seenValue T [(j (v n i), f n i), (j (v n k), f n k)]) atTop (𝓝 (b i k))) →
    a ≠ b 0 1 * b 2 3 - b 0 2 * b 1 3 + b 0 3 * b 1 2 → WickDefect (T.seen j)

end
end TargetReconstruction.Average
