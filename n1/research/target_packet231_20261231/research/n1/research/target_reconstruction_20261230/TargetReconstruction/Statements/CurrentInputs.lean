import TargetReconstruction.Statements.RightInputs

/-!
# The stress tensor from the supercurrent: statements

`RightInputs` has a stress tensor `T` among its data and asks for its laws, `StressLaws`. In `CurrentInputs` the stress tensor is defined: it is the variation of the supercurrent, `stressOf`. Of the eight clauses of `StressLaws`

* `momentum`, `conserved`, `tensor` and `star` are no inputs any more. They follow from the laws of the supercurrent, `LabelLaws` and `UpperFluxLaws`, with the right angles;
* `symmetric` is exchanged for `antisymmetric`: the antisymmetric part of the variation of the supercurrent is the curl of some label `R`;
* `spin`, `mean` and `generator` are kept in the same form, for `stressOf`.

`RightFromCurrent` says that `CurrentInputs` gives `RightInputs` with the same data, so it gives `Paper.SuperYangMills`. It is closed; the proof is in `TargetReconstruction/CurrentInputs.lean`. *`CurrentInputs` itself is not proved.*

**The proof on paper.** Let `δ* = o.adjointVariation δ`, `J` the current and `J* = o.star J`. The weights `b` are those of `boxFlux`: `1` for the time, `-I` in space.

1. `ConeFromFlux` and `RightUpperVacuum` give the Ward identities of `δ` and `δ*` beside all words, with the right angles only.
2. *`momentum`.* `σ_ν` contracted with `δ* J` is a tensor `T¹`. The Ward identity of `δ*` moves `δ*` from the current to the other fields. The flux of the current around the field `u i` is `δ` there. A second Ward identity of `δ*`, for the word with
   `δ (u i)`, leaves the label `δ δ* (u i) + δ* δ (u i)` at the place `i`. By `LabelLaws.algebra` it is a combination of the derivatives, and `tr σ_ρ σ_ν = 2 δ_{ρν}` selects one of them. The same holds for `T²`, with `δ J*`, by the reflection of the time.
3. *`star`.* The adjoint of `T¹` is `T²` with the sign of `StressLaws.star`. So the mean of the two has this property, and one of them alone does not have it.
4. *`conserved`.* The variations commute with the derivatives, and the current is conserved.
5. *`tensor`.* The current is covariant (`TargetLabels.rot`), so its flux is covariant under the right angles.
6. *The symmetric part.* By `antisymmetric` the mean of `T¹` and `T²` differs from its symmetric part by half a curl. A curl is conserved, since the derivatives commute, and its flux through a closed surface is zero. So 2 and 4 hold for the symmetric part too.

**What this is worth.** The Ward identity of the renormalization group is asked for one current only, the supercurrent (Steps 26 and 27). No step is finished by it, and one clause is an exchange. `algebra` is now used twice, for the cone and for `momentum`.

**`algebra` for all labels** is Steps 23 (a) and 27 (a) of the paper. A proof of it must not use Step 17. In the notes it is proved by Theorem 2 (c) of `overlap_schedule_symmetry_dec26.md`, from `momentum` for all labels, Lemma 1 (b) there. That route is correct, but it proves
`momentum` twice, and it would be a circle if `momentum` were then taken from the theorem here. `notes/algebra_all_labels.md` has an argument on paper without `momentum`, from the algebra on the current multiplet and the density of the words in its fields.

**No circle.** As in `RightInputs`: `UpperVacuum`, `WardFromFlux`, `SectorWard`, `ChargeExtension` and `Reconstruction` assume all rotations and must not be used.

This file has definitions only, except for the record `CurrentInputs.toRight`.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-! ## The stress tensor of the supercurrent -/

/-- The weights of `boxFlux`: `1` for the time and `-I` for the directions of space. -/
def weight (μ : Fin 4) : ℂ := if μ = 3 then 1 else -I

/-- The part `S_α` of the supercurrent, as labels. -/
def currentOf (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ) (μ : Fin 4) (α : Fin 2) : V := j (current z y μ (Fin.castAdd 2 α))

/-- **The variation of the supercurrent**, with Euclidean components: the mean of `σ_ν δ* J_μ` and `σ_ν δ J*_μ`, normalized by `LabelLaws.algebra`. The first index belongs to the current. -/
def variationTensor (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (μ ν : Fin 4) : V :=
  (weight μ / (8 * weight ν)) • ∑ α, ∑ β, sigma ν β α •
    (o.adjointVariation (δ β) (currentOf j z y μ α) + δ α (o.star (currentOf j z y μ β)))

/-- **The stress tensor**: the symmetric part of the variation of the supercurrent. -/
def stressOf (o : Ops V) (j : (Field → ℂ) →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) (μ ν : Fin 4) : V :=
  (1/2 : ℂ) • (variationTensor o j δ z y μ ν + variationTensor o j δ z y ν μ)

/-- The sign of `(μ,ν,ρ,σ)` as a permutation of the four axes, and zero if two of them are equal. -/
def orientation (μ ν ρ σ : Fin 4) : ℂ := (Matrix.of fun i k : Fin 4 => if ![μ,ν,ρ,σ] i = k then (1 : ℂ) else 0).det

/-- **What is left of the laws of the stress tensor.** `R` is any four labels; they need not be fields of the target. -/
structure CurrentLaws (o : Ops V) (G : Points V) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ)
    (R : Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ) : Prop where
  /-- **The antisymmetric part is a curl** (Step 26 (a), *paper*). This stands in place of `StressLaws.symmetric`; it is an exchange. The notes prove it by the classification of the fields of dimension four, Theorem 2 of
  `overlap_supercharge_algebra_dec25.md`: there `R` is a multiple of the axial current `λᵀ C γ_μ γ₅ λ`. The multiple is a part of `R` here, since nothing else is said about `R`. -/
  antisymmetric : ∀ μ ν, IsNull G (variationTensor o j δ z y μ ν - variationTensor o j δ z y ν μ - ∑ ρ, ∑ σ, orientation μ ν ρ σ • d ρ (R σ))
  /-- As `StressLaws.spin` (Step 27 (a), *paper*). -/
  spin : ∀ ρ σ k (i : Fin (k+1)) (u : Fin (k+1) → V) x, Function.Injective x →
    Tendsto (fun r => fluxOut (fun μ p => ((p - x i) ρ : ℂ) * G (k+2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ σ) u) -
        ((p - x i) σ : ℂ) * G (k+2) (Fin.cons p x) (Fin.cons (stressOf o j δ z y μ ρ) u)) (x i) r) (𝓝[>] 0)
      (𝓝 (G (k+1) x (Function.update u i (S ρ σ (u i))) + n ρ σ (u i) * G k (fun j => x (i.succAbove j)) fun j => u (i.succAbove j)))
  /-- As `StressLaws.mean`. -/
  mean : ∀ ρ σ v x, G 1 x (fun _ => S ρ σ v) = 0
  /-- As `StressLaws.generator` (Step 17, *paper*). -/
  generator : ∀ ρ σ, ρ ≠ σ → ∀ A B : ℝ → SL2, A 0 = 1 → B 0 = 1 → (∀ t, A t ∈ {a : SL2 | a.val ∈ unitaryGroup (Fin 2) ℂ} ∧ B t ∈ {b : SL2 | b.val ∈ unitaryGroup (Fin 2) ℂ}) →
    (∀ i j, DifferentiableAt ℝ (fun t => (A t).val i j) 0 ∧ DifferentiableAt ℝ (fun t => (B t).val i j) 0) → (∀ t, Turns (A t) (B t) (planar ρ σ t)) →
    ∀ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => G k x (Function.update u i (o.rot (A t,B t) v))) (G k x (Function.update u i (S ρ σ v))) 0

/-! ## The closed statements -/

/-- **`StressLaws` for the stress tensor of the supercurrent**, with the right angles only. -/
def StressFromCurrent : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (o' : Ops (Field → ℂ)) (j : (Field → ℂ) →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V) (z y w : ℂ) (G : Points V)
    (R : Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ),
    RightAngles o G → TargetLabels o o' j → LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w → UpperFluxLaws o G j δ z y →
      CurrentLaws o G j d δ z y R S n → StressLaws o G (stressOf o j δ z y) S n

/-- **Inputs with the supercurrent only.** The fields are those of `RightInputs`, without `T`, and with `current` in place of `stress`. -/
structure CurrentInputs where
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
  /-- The labels whose curl is the antisymmetric part of the variation of the supercurrent. -/
  R : Fin 4 → V
  /-- As in `RightInputs`. -/
  S : Fin 4 → Fin 4 → V → V
  n : Fin 4 → Fin 4 → V → ℂ
  countable : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤
  limit : LatticeLimit G j c N a β Z
  right : RightAngles o G
  current : CurrentLaws o G j d δ z y R S n
  labels : TargetLabels o o' j
  /-- For `algebra` see the head of this file. -/
  laws : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w
  flux : UpperFluxLaws o G j δ z y
  interaction : ShortDistance o G j
attribute [instance] CurrentInputs.group CurrentInputs.module

/-- `RightInputs` with the same data and the stress tensor of the supercurrent. -/
def CurrentInputs.toRight (X : CurrentInputs) (h : StressLaws X.o X.G (stressOf X.o X.j X.δ X.z X.y) X.S X.n) : RightInputs where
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
  T := stressOf X.o X.j X.δ X.z X.y
  S := X.S
  n := X.n
  countable := X.countable
  limit := X.limit
  right := X.right
  stress := h
  labels := X.labels
  laws := X.laws
  flux := X.flux
  interaction := X.interaction

/-- **`CurrentInputs` gives `RightInputs`**, with the same data (`CurrentInputs.toRight`). -/
def RightFromCurrent : Prop := ∀ X : CurrentInputs, StressLaws X.o X.G (stressOf X.o X.j X.δ X.z X.y) X.S X.n

/-- **The root for the supercurrent.** -/
def RootFromCurrent : Prop := Nonempty CurrentInputs → Paper.SuperYangMills

/-- The composition. -/
theorem rightFromCurrent_of (h : StressFromCurrent) : RightFromCurrent := fun X =>
  h X.V X.o X.o' X.j X.d X.δ X.z X.y X.w X.G X.R X.S X.n X.right X.labels X.laws X.flux X.current

theorem rootFromCurrent_of (h : StressFromCurrent) (r : RootFromRight) : RootFromCurrent := fun ⟨X⟩ => r ⟨X.toRight (rightFromCurrent_of h X)⟩

end
end TargetReconstruction
