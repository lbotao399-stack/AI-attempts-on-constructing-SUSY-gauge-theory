import TargetReconstruction.Cone.Nodes

/-!
# Two statements that several nodes use

Definitions only; the proofs are in `Words.lean` and `Points.lean`.
-/

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The labels are even or odd, and the product of the signs is `s`. -/
def Parity (o : Ops V) (s : ℂ) (w : PWord V) : Prop := ∃ ε : List ℂ, List.Forall₂ (fun e c => (c = 1 ∨ c = -1) ∧ o.par e.1 = c • e.1) w ε ∧ ε.prod = s

/-- Parity, reality and statistics for words at different points. -/
def WordsNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), RightAngles o G →
    (∀ w, Apart w → corr G (w.map fun e => (o.par e.1, e.2)) = corr G w) ∧
    (∀ w, Apart w → corr G (refl o w) = conj (corr G w)) ∧
    (∀ w w' : PWord V, Apart w → w.Perm w' → (∀ e ∈ w, o.par e.1 = e.1) → corr G w' = corr G w) ∧
    (∀ (a b c d : PWord V) (s s' : ℂ), Apart (a ++ b ++ c ++ d) → Parity o s b → Parity o s' c →
      corr G (a ++ c ++ b ++ d) = (if s = -1 ∧ s' = -1 then -1 else 1) * corr G (a ++ b ++ c ++ d))

/-- Positivity, symmetry and contraction for fields at points, as limits of smeared fields. -/
def PointsNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), RightAngles o G →
    (∀ n (c : Fin n → ℂ) (w : Fin n → PWord V), (∀ i, Ready (w i)) → 0 ≤ (∑ i, ∑ j, conj (c i) * c j * corr G (refl o (w i) ++ w j)).re) ∧
    (∀ a b, Ready a → Ready b → corr G (refl o a ++ b) = conj (corr G (refl o b ++ a))) ∧
    ∀ a b, Ready a → Ready b → ∃ C : ℝ, ∀ t ≥ (0:ℝ), ‖corr G (refl o a ++ shift (-(t • axis 3)) b)‖ ≤ C

end
end TargetReconstruction.Cone
