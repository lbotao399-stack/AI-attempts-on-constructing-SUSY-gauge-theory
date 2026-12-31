import TargetReconstruction.Statements.RotationFromStress

/-!
# The generators of the rotations of the labels: definition and statement

`StressLaws.generator` says that a datum `S ρ σ` is the derivative of `o.rot` along the turns in the plane `ρσ`. Here `S ρ σ` is defined as this derivative, and `GeneratorOfRot` says that the clause then holds. It is closed.

`V` has no topology. So "derivative" means the derivative of every linear functional `r : V → ℂ`. It exists since `o.rot` is polynomial and the orbit of a label spans a finite-dimensional space (`Ops.polynomial`, `Ops.finite`). It does not depend on the
path in `SL2 × SL2`: the two lifts of the turns that start at `1` have the same derivative at `0`, since the matrices have determinant one.
-/

namespace TargetReconstruction
open Matrix Complex Paper
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- `(A,B)` is a path of unitary matrices from `1`, differentiable at `0`, which belongs to the turns in the plane `ρσ`. These are the premises of `StressLaws.generator`. -/
def TurnPath (ρ σ : Fin 4) (A B : ℝ → SL2) : Prop :=
  A 0 = 1 ∧ B 0 = 1 ∧ (∀ t, A t ∈ {a : SL2 | a.val ∈ unitaryGroup (Fin 2) ℂ} ∧ B t ∈ {b : SL2 | b.val ∈ unitaryGroup (Fin 2) ℂ}) ∧
    (∀ i j, DifferentiableAt ℝ (fun t => (A t).val i j) 0 ∧ DifferentiableAt ℝ (fun t => (B t).val i j) 0) ∧ ∀ t, Turns (A t) (B t) (planar ρ σ t)

/-- `s` is the derivative at `0` of the label `v` under all turns in the plane `ρσ`. -/
def IsTurned (o : Ops V) (ρ σ : Fin 4) (v s : V) : Prop :=
  ∀ A B, TurnPath ρ σ A B → ∀ r : V →ₗ[ℂ] ℂ, HasDerivAt (fun t : ℝ => r (o.rot (A t,B t) v)) (r s) 0

open Classical in
/-- **The generator of the turns in the plane `ρσ`** on the labels: the derivative of `o.rot` at `1`. It is `0` for `ρ = σ`: there is no turn in this case, so `IsTurned` says nothing. The other case of `0`, that there is no derivative, is excluded by
`GeneratorOfRot`. -/
def turnGenerator (o : Ops V) (ρ σ : Fin 4) (v : V) : V := if h : ρ ≠ σ ∧ ∃ s, IsTurned o ρ σ v s then h.2.choose else 0

/-- **The derivative exists.** Then `StressLaws.generator` holds for `S = turnGenerator o` and every `G`, since `G k x` is linear at each place. -/
def GeneratorOfRot : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (ρ σ : Fin 4), ρ ≠ σ → ∀ v, IsTurned o ρ σ v (turnGenerator o ρ σ v)

end
end TargetReconstruction
