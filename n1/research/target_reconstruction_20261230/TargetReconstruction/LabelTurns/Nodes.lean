import TargetReconstruction.LabelTurns.Laws
import TargetReconstruction.Rotation.IntegrateGenerate

/-!
# All rotations of the labels: the nodes of the proof

`LabelsFromTurns` (`LabelTurns/Quarter.lean`), with the five laws `TurnLaws` of the stress tensor, is reduced to five closed statements. `LabelTurns/Compose.lean` proves that they give it. Neither the cone nor a rotation of the correlations by an angle that is no right angle occurs.

* `ReflectNode`: the reflection of the time for the functions at all different points.
* `SpinStarNode`: the matrices `S` of the flux respect labels with field zero, and commute with the adjoint up to a sign.
* `PlaneNode`: the same for the turns in the plane of two axes.
* `GroupNode`: from the six planes to all unitary matrices.
* `DenseNode`: from unitary matrices to `SL(2,ℂ) × SL(2,ℂ)`, since the action is polynomial.
-/

namespace TargetReconstruction.LabelTurns
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction TargetReconstruction.Rotation.Integration
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The reflection of the time, for the functions: adjoint labels in reversed order at the reflected points. -/
def Reflects (o : Ops V) (G : Points V) : Prop :=
  ∀ k (x : Fin k → Space) (u : Fin k → V), Function.Injective x → conj (G k x u) = G k (fun i => flip (x i.rev)) fun i => o.star (u i.rev)

/-- The sign of the plane `ρ σ` under the reflection of the time. -/
def sign (ρ σ : Fin 4) : ℝ := (if ρ = 3 then -1 else 1) * (if σ = 3 then -1 else 1)

/-- What the flux gives for the matrices `S`. -/
structure SpinLaws (o : Ops V) (G : Points V) (S : Fin 4 → Fin 4 → V → V) : Prop where
  null : ∀ ρ σ v, IsNull G v → IsNull G (S ρ σ v)
  star : ∀ ρ σ v, IsNull G (o.star (S ρ σ v) - (sign ρ σ : ℂ) • S ρ σ (o.star v))

/-- The two clauses for one pair of matrices. The pair `(conj B, conj A)` belongs to the reflected rotation. -/
def Good (o : Ops V) (G : Points V) (A B : SL2) : Prop :=
  (∀ v, IsNull G v → IsNull G (o.rot (A,B) v)) ∧
    ∀ A' B' : SL2, IsConj B A' → IsConj A B' → ∀ v, IsNull G (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v))

/-- The clause `real` holds for smeared words with decreasing times. At points with different times it follows with small profiles; any order of the times is reached by exchanges, with labels of definite parity; equal times by continuity. -/
def ReflectNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), QuarterAngles o G → Reflects o G

/-- For a label with field zero the flux vanishes. The reflection maps the flux of the angular current around `v` to `sign` times the flux around `o.star v`. In both cases a number is left, and `mean` says that it is zero. -/
def SpinStarNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ),
    QuarterAngles o G → Reflects o G → TurnLaws o G T S n → SpinLaws o G S

/-- The turns of one plane, by a linear differential equation on a finite-dimensional space of labels. -/
def PlaneNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ),
    QuarterAngles o G → TurnLaws o G T S n → SpinLaws o G S →
      ∀ (ρ σ : Fin 4) (a b : ℝ → SL2), ρ ≠ σ → Circle a → Circle b → (∀ t, Turns (a t) (b t) (planar ρ σ (2*t))) → ∀ t, Good o G (a t) (b t)

/-- The turns of the planes generate all pairs of unitary matrices. -/
def GroupNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V),
    (∀ (ρ σ : Fin 4) (a b : ℝ → SL2), ρ ≠ σ → Circle a → Circle b → (∀ t, Turns (a t) (b t) (planar ρ σ (2*t))) → ∀ t, Good o G (a t) (b t)) →
      ∀ A B : SL2, A.val ∈ unitaryGroup (Fin 2) ℂ → B.val ∈ unitaryGroup (Fin 2) ℂ → Good o G A B

/-- A polynomial that vanishes on the pairs of unitary matrices vanishes on `SL(2,ℂ) × SL(2,ℂ)`. -/
def DenseNode : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V), QuarterAngles o G →
    (∀ A B : SL2, A.val ∈ unitaryGroup (Fin 2) ℂ → B.val ∈ unitaryGroup (Fin 2) ℂ → Good o G A B) → ∀ A B, Good o G A B

end
end TargetReconstruction.LabelTurns
