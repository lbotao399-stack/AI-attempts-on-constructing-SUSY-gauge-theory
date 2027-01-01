import TargetReconstruction.Statements.TargetCutoffs
import Paper.Tame

/-!
# The lattice of the target: the parts of the proof

Statements only, with the algebra of observables. The parts are

* one lattice step: `StepExpectation`, `StepTame`;
* the algebra of tame observables and the expectation value on it: `LinearExpectation`, `EvenCommutes`, `OddAnticommutes`;
* sums over periods: `WrappedLinear`, `WrappedContinuous`, `WrappedSeam`, `WrappedStep`, `WrappedBox`.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap
noncomputable section

/-- **The observables**: bounded measurable functions of the links with values in the Grassmann algebra. -/
def Observables (N : ℕ+) : Subalgebra ℂ (GaugeField (N*2) → Grassmann N) where
  carrier := {O | Tame O}
  mul_mem' := fun h g => Tame.mul (n := Component N) h g
  add_mem' := fun h g => Tame.add h g
  algebraMap_mem' := fun r => tame_const (algebraMap ℂ (Grassmann N) r)

/-- The step of an observable. -/
def stepObservable {N : ℕ+} (μ : Fin 4) (O : GaugeField (N*2) → Grassmann N) : GaugeField (N*2) → Grassmann N :=
  fun U => stepGluino μ (O (stepLinks μ U))

/-! ## One lattice step -/

def StepExpectation : Prop :=
  ∀ (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (μ : Fin 4) (O : GaugeField (N*2) → Grassmann N), expectation β c (stepObservable μ O) = expectation β c O

def StepTame : Prop := ∀ (N : ℕ+) (μ : Fin 4) (O : GaugeField (N*2) → Grassmann N), Tame O → Tame (stepObservable μ O)

/-! ## The algebra -/

/-- The expectation value is linear on the observables, and it is `1` on the constant `1`. -/
def LinearExpectation : Prop :=
  ∀ (N : ℕ+) (β : ℝ) (c : SU2 → ℝ), IsCutoff c → ∃ E : Observables N →ₗ[ℂ] ℂ, (∀ O, E O = expectation β c O.1) ∧ E 1 = 1

def EvenCommutes : Prop := ∀ (N : ℕ+) (A B : Grassmann N), gluinoParity A = A → A * B = B * A

def OddAnticommutes : Prop := ∀ (N : ℕ+) (A B : Grassmann N), gluinoParity A = -A → gluinoParity B = -B → A * B = -(B * A)

/-! ## Sums over periods -/

def WrappedLinear : Prop :=
  ∀ (d : ℝ) (b : Bool) (y : Space), 0 < d →
    (∀ f g, wrapped d b (f + g) y = wrapped d b f y + wrapped d b g y) ∧ ∀ (r : ℂ) f, wrapped d b (r • f) y = r * wrapped d b f y

def WrappedContinuous : Prop := ∀ (d : ℝ) (b : Bool) (y : Space), 0 < d → Continuous fun f : Test => wrapped d b f y

/-- A shift by one period exchanges even and odd. -/
def WrappedSeam : Prop :=
  ∀ (d : ℝ) (b : Bool) (y : Space) (μ : Fin 4) (f f' : Test), 0 < d → (∀ x, f' (x + d • EuclideanSpace.single μ 1) = f x) → wrapped d b f' y = wrapped d (!b) f y

open Classical in
/-- A shift by one spacing goes to the next site, and at the seam it exchanges even and odd. -/
def WrappedStep : Prop :=
  ∀ (N : ℕ+) (d : ℝ) (b : Bool) (μ : Fin 4) (x : Lattice N) (f f' : Test), 0 < d → (∀ y, f' (y + (d / N) • EuclideanSpace.single μ 1) = f y) →
    wrapped d b f' (position (d / N) (x + unitStep μ)) = wrapped d (if AtSeam μ x then !b else b) f (position (d / N) x)

/-- Inside the box only the translate by zero is left. -/
def WrappedBox : Prop :=
  ∀ (N : ℕ+) (d : ℝ) (x : Lattice N) (f : Test), 0 < d → (∀ y ∈ tsupport f, ∀ μ, |y μ| < d / 2) →
    wrapped d true f (position (d / N) x) = f (position (d / N) x) ∧ wrapped d false f (position (d / N) x) = 0

end
end TargetReconstruction
