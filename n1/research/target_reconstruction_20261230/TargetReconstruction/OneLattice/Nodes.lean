import TargetReconstruction.Statements.OneLattice
import SchwartzKernel.Basic

/-!
# Nodes for `ConvergesFromCutoffs`

A statement without supports is enough. If continuous linear forms on the test functions of all points converge for each product of test functions, then they converge for each test function, and the limit is continuous (`LimitNode`).
It is used twice, for the forms `P ↦ latticeCorrelation (χ P)` with a fixed product `χ` of cutoff functions: first for the cutoff at a long period, then for the limits at the periods.
-/

namespace TargetReconstruction.OneLattice
open MeasureTheory Filter Paper
open scoped Topology SchwartzMap
noncomputable section

/-- Test functions of `k` points. -/
abbrev Joint (k : ℕ) := 𝓢(Fin k → Space, ℂ)

/-- `P` is the product of the functions `g j`. -/
def IsProduct {k : ℕ} (g : Fin k → Test) (P : Joint k) : Prop := ∀ x, P x = ∏ j, g j (x j)

/-- **Uniform boundedness for multilinear forms** (Baire). -/
def BoundNode : Prop :=
  ∀ (k : ℕ) (L : ℕ → MultilinearMap ℂ (fun _ : Fin k => Test) ℂ), (∀ n, Continuous fun g => L n g) → (∀ g, ∃ C : ℝ, ∀ n, ‖L n g‖ ≤ C) →
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ n g, ‖L n g‖ ≤ C * ∏ j, SchwartzKernel.sn m (g j)

/-- **Convergence for products gives convergence.** -/
def LimitNode : Prop :=
  ∀ (k : ℕ) (A : ℕ → Joint k →L[ℂ] ℂ), (∀ (g : Fin k → Test) P, IsProduct g P → ∃ z, Tendsto (fun n => A n P) atTop (𝓝 z)) →
    ∃ T : Joint k →L[ℂ] ℂ, ∀ P, Tendsto (fun n => A n P) atTop (𝓝 (T P))

/-- **A partition of one by products** near a compact set of decreasing times. The factors of each product have decreasing times. -/
def PartitionNode : Prop :=
  ∀ (k : ℕ) (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k → ∃ (r : ℕ) (χ : Fin r → Fin k → Test),
    (∀ i j, HasCompactSupport (χ i j)) ∧ (∀ i a b, a < b → ∀ x ∈ tsupport (χ i a), ∀ y ∈ tsupport (χ i b), y 3 < x 3) ∧
    ∀ x ∈ K, ∑ i, ∏ j, χ i j (x j) = 1

/-- **The assembly.** -/
def AssemblyNode : Prop := LimitNode → PartitionNode → BoxWords → ConvergesFromCutoffs

end
end TargetReconstruction.OneLattice
