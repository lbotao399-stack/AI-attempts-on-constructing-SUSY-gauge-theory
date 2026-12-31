import TargetReconstruction.Statements.AverageInputs
import TargetReconstruction.Statements.RotationFromStress

/-!
# Inputs with the right angles only: statements

`AverageInputs.euclidean` contains all rotations of `SU(2) × SU(2)` (Step 17). `RightInputs` has in its place

* `right`: the same properties with the right angles only, which are symmetries of the lattice;
* `stress`: a stress tensor among the labels, whose flux around each field is the infinitesimal motion of this field.

All other fields are those of `AverageInputs`. `AverageFromRight` says that `RightInputs` gives `AverageInputs` with the same data, so it gives `Paper.SuperYangMills`. It is closed. The order of its proof:

1. `RightUpperVacuum`: with the right angles only, `UpperFluxLaws` gives `FluxLaws`, that is, the vacuum energy density is zero.
2. `ConeFromFlux`: the flux of the supercurrent gives the forward cone, `EuclideanCone`.
3. `RotationFromStress`: the cone and the stress tensor give all rotations, `Euclidean`.

**No circle.** `UpperVacuum`, `WardFromFlux`, `SectorWard`, `ChargeExtension` and `Reconstruction` assume all rotations. They come after 3 only. In 1 `UpperVacuum` must not be used in place of `RightUpperVacuum`.

This is less to prove for Step 17, and an input more for Steps 26 (a) and 27 (a): in `AverageInputs` no stress tensor occurs. No step is finished by it. `StressLaws.generator` still says that `o.rot` is the action whose generators
are the matrices of the flux, and `RightAngles.rotation` that the lattice acts on the labels by `o.rot` at the right angles.

This file has definitions only, except for the record `RightInputs.toAverage`.
-/

namespace TargetReconstruction
open Paper
noncomputable section

/-- **Inputs with the right angles.** The fields are those of `AverageInputs`, with `right` and `stress` in place of `euclidean`. Each one is a statement about the lattice, the correlations `G` and the labels. -/
structure RightInputs where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  o : Ops V
  o' : Ops (Field → ℂ)
  j : (Field → ℂ) →ₗ[ℂ] V
  d : Fin 4 → V →ₗ[ℂ] V
  δ : Fin 2 → V →ₗ[ℂ] V
  z : ℂ
  y : ℂ
  w : ℂ
  G : Points V
  c : SU2 → ℝ
  N : ℕ → ℕ → ℕ+
  a : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ
  /-- The stress tensor, with Euclidean components. It need not be a field of the target. -/
  T : Fin 4 → Fin 4 → V
  /-- The matrices on the labels that belong to the flux of the angular momentum, and the numbers in this flux. -/
  S : Fin 4 → Fin 4 → V → V
  n : Fin 4 → Fin 4 → V → ℂ
  countable : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤
  limit : LatticeLimit G j c N a β Z
  /-- Steps 14 to 16, 18 and the energy bounds of Step 20; the action of the right angles on the labels (Step 17) (*paper*). -/
  right : RightAngles o G
  /-- Steps 26 (a) and 27 (a) for the stress tensor, and the generators of `o.rot` (Step 17) (*paper*). -/
  stress : StressLaws o G T S n
  labels : TargetLabels o o' j
  laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w
  flux : UpperFluxLaws o G j δ z y
  interaction : ShortDistance o G j
attribute [instance] RightInputs.group RightInputs.module

/-- `AverageInputs` with the same data. -/
def RightInputs.toAverage (X : RightInputs) (h : Euclidean X.o X.G) : AverageInputs where
  V := X.V
  o := X.o
  o' := X.o'
  j := X.j
  d := X.d
  δ := X.δ
  z := X.z
  y := X.y
  w := X.w
  G := X.G
  c := X.c
  N := X.N
  a := X.a
  β := X.β
  Z := X.Z
  countable := X.countable
  limit := X.limit
  euclidean := h
  labels := X.labels
  laws := X.laws
  flux := X.flux
  interaction := X.interaction

/-- **The inputs with the right angles give `AverageInputs`**, with the same data (`RightInputs.toAverage`). -/
def AverageFromRight : Prop := ∀ X : RightInputs, Euclidean X.o X.G

/-- **The root for the right angles.** -/
def RootFromRight : Prop := Nonempty RightInputs → Paper.SuperYangMills

end
end TargetReconstruction
