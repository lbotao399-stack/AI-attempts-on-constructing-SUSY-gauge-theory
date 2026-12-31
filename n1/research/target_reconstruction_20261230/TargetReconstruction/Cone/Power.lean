import TargetReconstruction.Cone.Tools

/-!
# The power of the time for one slim word

A statement that N9 and N10 use. Definitions only; the proof is in `PowerBound.lean`.
-/

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Smooth profiles; the times decrease from left to right. -/
def Layers {k : ℕ} (η : Fin k → ℝ → ℝ) (g : Fin k → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ i, TimeBump (η i) ∧ Bump (g i)) ∧ ∀ i j, i < j → ∀ s ∈ tsupport (η i), ∀ s' ∈ tsupport (η j), s' < s

/-- The word with the times on the scale `t`. -/
def scaled {k : ℕ} (u : Fin k → V) (η : Fin k → ℝ → ℝ) (g : Fin k → (Fin 3 → ℝ) → ℝ) (t : ℝ) : FWord V := List.ofFn fun i => (u i, plate (η i) t (g i))

/-- The product of a slim word with itself, moved in space by `a`, is at most a power of `1/t`, uniformly in `a` and in the distance `T ≥ t` of the times. -/
def PowerNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), RightAngles o G → ∀ k (u : Fin k → V) η g, Layers η g →
    ∃ (K : ℕ) (C : ℝ), ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ T, t ≤ T → ∀ a : Space, a 3 = 0 →
      ‖fcorr G (fmove ((T/2) • axis 3) (fmirror o (scaled u η g t)) ++ fmove (a - (T/2) • axis 3) (scaled u η g t))‖ ≤ C / t^K

end
end TargetReconstruction.Cone
