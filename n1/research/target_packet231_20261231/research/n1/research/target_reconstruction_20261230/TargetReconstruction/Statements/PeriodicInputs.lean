import TargetReconstruction.Statements.CurrentInputs
import TargetReconstruction.Statements.Generator
import TargetReconstruction.Statements.PeriodicLimit

/-!
# The target from the supercurrent and the correlations at fixed periods: statements

`PeriodicInputs` is `CurrentInputs` with two changes.

1. **The right angles.** In place of `right : RightAngles o G` there are the correlations `C i` on tori with the periods `p i`, after the cutoff limit, with their laws `PeriodicLaws`, and `PointLimit`: they converge to smooth functions `G`. By
   `RightAnglesFromPeriods` this gives `RightAngles`; in particular positivity and the energy bounds (Steps 18 and 20) are no inputs any more. They are replaced by exact laws at each period and one estimate for many separated fields.
2. **The generators.** `S` is no datum any more. It is `turnGenerator o`, the derivative of `o.rot`, and the clause `generator` is proved from this definition (`GeneratorOfRot`).

`RootFromPeriods` says that `PeriodicInputs` gives `Paper.SuperYangMills`. It is closed, and it follows from `RightAnglesFromPeriods`, `GeneratorOfRot` and `RootFromCurrent` (`rootFromPeriods_of`); the proof is in `PeriodicInputs.lean`. *`PeriodicInputs` itself is not proved, and no step is finished by it.*

| field | step of the paper |
|---|---|
| `limit` | 13–15 for the fields of the target, with the bounds at decreasing times |
| `periodic`, `points` | 14–18; the notes for each clause are listed in `Statements/PeriodicLimit.lean` |
| `labels` | 17, 18, 23, for the fields of the target among all labels |
| `variation`: `antisymmetric` | 26 (a) |
| `variation`: `spin`, `mean` | 27 (a), 17 |
| `laws` | 23 (a), 26, 27 (a) |
| `flux` | 27, 30 (a) |
| `interaction` | 22 |

**The two limits are separate data.** `limit` speaks about the lattice of the target and its 66 fields, and `periodic` about all labels. On paper both come from the same lattices: `C i` is the limit of the cutoff at the period `p i`. This is not asked here, since the proof does not use it: both have the same limit `G`.

**No circle.** As in `CurrentInputs`. `PeriodicLaws` and `PointLimit` are properties of the correlations before Step 19: a proof of them must not use the forward cone, all rotations of the correlations, or `RightAngles`.

This file has definitions only, except for the composition.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **`CurrentLaws` for the generators of `o.rot`**: `S = turnGenerator o`, and no clause `generator`. -/
structure VariationLaws (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ)
    (R : Fin 4 → V) (n : Fin 4 → Fin 4 → V → ℂ) : Prop where
  /-- As `CurrentLaws.antisymmetric`: the antisymmetric part of the variation of the supercurrent is a curl (Step 26 (a), *paper*). -/
  antisymmetric : ∀ μ ν, IsNull G (variationTensor o j δ z y μ ν - variationTensor o j δ z y ν μ - ∑ ρ, ∑ σ, orientation μ ν ρ σ • d ρ (R σ))
  /-- As `CurrentLaws.spin` (Step 27 (a), *paper*): the flux of the angular current around a field turns this field like `o.rot`. -/
  spin : ∀ ρ σ k (i : Fin (k+1)) (u : Fin (k+1) → V) x, Function.Injective x →
    Tendsto (fun r => fluxOut (fun μ p => ((p - x i) ρ : ℂ) * G (k+2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ σ) u) -
        ((p - x i) σ : ℂ) * G (k+2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ ρ) u)) (x i) r) (𝓝[>] 0)
      (𝓝 (G (k+1) x (Function.update u i (turnGenerator o ρ σ (u i))) + n ρ σ (u i) * G k (fun j => x (i.succAbove j)) fun j => u (i.succAbove j)))
  /-- As `CurrentLaws.mean`: the vacuum value of a turned label does not change to first order. -/
  mean : ∀ ρ σ v x, G 1 x (fun _ => turnGenerator o ρ σ v) = 0

/-- **Inputs with the supercurrent and the correlations at fixed periods.** The fields are those of `CurrentInputs`, without `S`, with `periodic` and `points` in place of `right`, and with `variation` in place of `current`. -/
structure PeriodicInputs where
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
  /-- The periods. -/
  p : ℕ → ℝ
  /-- The correlations of all labels at these periods, after the cutoff limit. -/
  C : ℕ → Word V → ℂ
  /-- As in `CurrentInputs`. -/
  R : Fin 4 → V
  n : Fin 4 → Fin 4 → V → ℂ
  countable : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤
  limit : LatticeLimit G j c N a β Z
  periodic : PeriodicLaws o p C
  points : PointLimit o G C
  variation : VariationLaws o G j d δ z y R n
  labels : TargetLabels o o' j
  /-- For `algebra` see the head of `Statements/CurrentInputs.lean`. -/
  laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w
  flux : UpperFluxLaws o G j δ z y
  interaction : ShortDistance o G j
attribute [instance] PeriodicInputs.group PeriodicInputs.module

/-- **The root for fixed periods.** -/
def RootFromPeriods : Prop := Nonempty PeriodicInputs → Paper.SuperYangMills

/-! ## The composition -/

theorem VariationLaws.toCurrent (h : GeneratorOfRot) {o : Ops V} {G : Points V} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V} {δ : Fin 2 → V →ₗ[ℂ] V} {z y : ℂ} {R : Fin 4 → V} {n : Fin 4 → Fin 4 → V → ℂ}
    (l : VariationLaws o G j d δ z y R n) : CurrentLaws o G j d δ z y R (turnGenerator o) n where
  antisymmetric := l.antisymmetric
  spin := l.spin
  mean := l.mean
  generator := fun ρ σ hρ A B hA hB hu hd ht v k i u x _ => by
    simpa using h V o ρ σ hρ v A B ⟨hA, hB, hu, hd, ht⟩ ((G k x).toLinearMap u i)

/-- `CurrentInputs` with the same data. -/
def PeriodicInputs.toCurrent (X : PeriodicInputs) (h : RightAnglesFromPeriods) (g : GeneratorOfRot) : CurrentInputs where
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
  R := X.R
  S := turnGenerator X.o
  n := X.n
  countable := X.countable
  limit := X.limit
  right := h X.V X.o X.G X.p X.C X.periodic X.points
  current := X.variation.toCurrent g
  labels := X.labels
  laws := X.laws
  flux := X.flux
  interaction := X.interaction

theorem rootFromPeriods_of (h : RightAnglesFromPeriods) (g : GeneratorOfRot) (r : RootFromCurrent) : RootFromPeriods := fun ⟨X⟩ => r ⟨X.toCurrent h g⟩

end
end TargetReconstruction
