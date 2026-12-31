import TargetReconstruction.Statements.PointsFromWords
import TargetReconstruction.Periodic.Nodes
import SchwartzKernel.Atom

/-!
# Smooth functions from the smeared correlations: the nodes of the proof

`PointsFromWords` is reduced to six closed statements. `Words/Compose.lean` proves that they give it.

* `LawNode`: what the limit of the periods gives for `W`: linearity, translations, and the bound for fields in cells.
* `ShellNode`: with `Momentum`, derivatives of the test functions cost no norm. Each derivative becomes one more field in a new shell.
* `DecayNode`, `RebuildNode`: a multilinear functional of test functions near some points, for which derivatives cost no norm, is the integral against a smooth function.
* `LocalNode`: this for `W`, near each tuple of different points.
* `AssembleNode`: the definition of `pointsOf`, and all words, by a partition of the test functions.
-/

namespace TargetReconstruction.Words
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction TargetReconstruction.Periodic
open scoped Topology ContDiff SchwartzMap LineDeriv
noncomputable section

variable {V : Type}

/-- The derivative of a test function in the direction `σ`. -/
def der (σ : Fin 4) (f : Test) : Test := ∂_{(EuclideanSpace.single σ 1 : Space)} f

/-- The test function number `j` lies in the ball with radius `ρ` around `y j`. -/
def Near {k : ℕ} (y : Fin k → Space) (ρ : ℝ) (g : Fin k → Test) : Prop := ∀ j, tsupport (g j) ⊆ Metric.closedBall (y j) ρ

/-- The word of the fields `v` with the test functions `g`. -/
def word {k : ℕ} (v : Fin k → V) (g : Fin k → Test) : Word V := List.ofFn fun j => (v j, g j)

/-- **Derivatives cost no norm**, for a function of test functions near the points `y`: the order `r` does not depend on the number `m` of derivatives. -/
def FreeDerivatives {k : ℕ} (y : Fin k → Space) (ρ : ℝ) (r : ℕ) (L : (Fin k → Test) → ℂ) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ g, Near y ρ g → ‖L g‖ ≤ C * ∏ j, size r (g j) ∧ ∀ i σ, ‖L (Function.update g i ((der σ)^[m] (g i)))‖ ≤ C * ∏ j, size r (g j)

/-- `L` is the integral against the function `H` near the points `y`, and `H` is smooth there. -/
def IsKernel {k : ℕ} (y : Fin k → Space) (ρ : ℝ) (L : (Fin k → Test) → ℂ) (H : (Fin k → Space) → ℂ) : Prop :=
  ContDiffOn ℝ ∞ H {x | ∀ j, x j ∈ Metric.ball (y j) ρ} ∧ ∀ g, Near y ρ g → L g = ∫ x : Fin k → Space, (∏ j, g j (x j)) * H x

/-- The bound for fields in cells, for all words. -/
def CellBounded (ℓ : ℝ) (W : Word V → ℂ) : Prop := ∃ C : Constants V, ∀ κ c w, InCells ℓ κ c w → ‖W w‖ ≤ C.factors κ c w

/-- What the limit gives directly for words with disjoint supports. -/
structure SmearedLaws [AddCommGroup V] [Module ℂ V] (W : Word V → ℂ) : Prop where
  empty : W [] = 1
  linear_label : ∀ (u u' : Word V) (z : ℂ) v v' f, Disjoined (u ++ (v,f) :: u') → W (u ++ (z • v + v', f) :: u') = z * W (u ++ (v,f) :: u') + W (u ++ (v',f) :: u')
  linear_test : ∀ (u u' : Word V) (z : ℂ) v f f', Disjoined (u ++ (v,f) :: u') → Disjoined (u ++ (v,f') :: u') →
    W (u ++ (v, z • f + f') :: u') = z * W (u ++ (v,f) :: u') + W (u ++ (v,f') :: u')
  translation : ∀ (a : Space) (w w' : Word V), Disjoined w → List.Forall₂ (ShiftOf a) w w' → W w' = W w

/-- The laws of the limit. -/
def LawNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (W : Word V → ℂ) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ), PeriodicLaws o d S →
    (∀ w, Disjoined w → Tendsto (fun i => S i w) atTop (𝓝 (W w))) → SmearedLaws W ∧ ∃ ℓ > 0, CellBounded ℓ W

/-- **One derivative costs one shell.** -/
def ShellNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (W : Word V → ℂ) (ℓ : ℝ), 0 < ℓ → SmearedLaws W → CellBounded ℓ W → Momentum W →
    ∀ k (y : Fin k → Space) (v : Fin k → V), Function.Injective y →
      ∃ ρ > 0, ∃ r, (∀ i j, i ≠ j → Disjoint (Metric.closedBall (y i) ρ) (Metric.closedBall (y j) ρ)) ∧ FreeDerivatives y ρ r fun g => W (word v g)

/-- **Rapid decay in the frequencies.** `atom w (y,ξ)` is the window `w`, moved by `y` and multiplied by the wave with the frequency `ξ`. -/
def DecayNode : Prop :=
  ∀ k (y : Fin k → Space) (ρ : ℝ) (r : ℕ) (L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ), 0 < ρ → FreeDerivatives y ρ r L →
    ∀ w : Test, tsupport w ⊆ Metric.closedBall 0 (ρ/2) → ∀ N : ℕ, ∃ C : ℝ, ∀ p : Fin k → Space × Space, (∀ j, (p j).1 ∈ Metric.closedBall (y j) (ρ/2)) →
      (1 + ∑ j, ‖(p j).2‖) ^ N * ‖L fun j => SchwartzKernel.atom w (p j)‖ ≤ C

/-- **The smooth function from the decay.** -/
def RebuildNode : Prop :=
  ∀ k (y : Fin k → Space) (ρ : ℝ) (r : ℕ) (L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ), 0 < ρ →
    (∃ C : ℝ, ∀ g, Near y ρ g → ‖L g‖ ≤ C * ∏ j, size r (g j)) →
    (∀ w : Test, tsupport w ⊆ Metric.closedBall 0 (ρ/2) → ∀ N : ℕ, ∃ C : ℝ, ∀ p : Fin k → Space × Space, (∀ j, (p j).1 ∈ Metric.closedBall (y j) (ρ/2)) →
      (1 + ∑ j, ‖(p j).2‖) ^ N * ‖L fun j => SchwartzKernel.atom w (p j)‖ ≤ C) →
    ∃ H, IsKernel y (ρ/4) L H

/-- `W` has a smooth function near each tuple of different points. -/
def LocalKernels [AddCommGroup V] [Module ℂ V] (W : Word V → ℂ) : Prop :=
  ∀ k (y : Fin k → Space) (v : Fin k → V), Function.Injective y → ∃ ρ > 0, ∃ H, IsKernel y ρ (fun g => W (word v g)) H

/-- By functions that are one near the points, `W (word v ·)` becomes a multilinear map on all test functions. -/
def LocalNode : Prop :=
  DecayNode → RebuildNode → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (W : Word V → ℂ), SmearedLaws W →
    (∀ k (y : Fin k → Space) (v : Fin k → V), Function.Injective y →
      ∃ ρ > 0, ∃ r, (∀ i j, i ≠ j → Disjoint (Metric.closedBall (y i) ρ) (Metric.closedBall (y j) ρ)) ∧ FreeDerivatives y ρ r fun g => W (word v g)) → LocalKernels W

/-- **`pointsOf W` is this function**, and by a partition of the test functions `W` is the integral against it for all words with disjoint supports. -/
def AssembleNode : Prop :=
  SplitNode → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (W : Word V → ℂ), SmearedLaws W → LocalKernels W →
    (∀ k v, ContDiffOn ℝ ∞ (fun y => pointsOf W k y v) {y | Function.Injective y}) ∧ ∀ w, Disjoined w → W w = value (pointsOf W) w

end
end TargetReconstruction.Words
