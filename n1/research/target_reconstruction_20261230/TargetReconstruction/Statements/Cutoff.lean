import TargetReconstruction.Statements.PeriodicLimit

/-!
# The exact laws at a fixed period from finite cutoffs: statements (Steps 14, 15, 17)

At a finite cutoff the correlations on a torus are expectation values `E (Φ v₁ f₁ ⋯ Φ vₖ fₖ)`: `E` is a normalized linear functional on an algebra (functions of the finitely many link variables with values in the
Grassmann algebra), and `Φ v f` is one smeared field, a finite sum over the sites. The laws below speak about **one** field, or about a change of variables of `E`. They are finite identities, without any limit.
The only statement about a limit is `limit`: the expectation values of separate words converge.

`FirstFromCutoff` and `TurnsFromCutoff` say that ten of the fourteen clauses of `PeriodicLaws` follow. **They are not proved here.** The hypotheses are not proved either.

| clause of `PeriodicLaws` | source here |
|---|---|
| `empty` | `one` |
| `linear_label`, `linear_test` | the types of `E` and `Φ` |
| `even`, `odd`, `seam` | the laws of the same name, for one or two fields |
| `translation`, for all vectors | `grid`, for the vectors of the grid at each cutoff, with `spacing` and `continuous` |
| `rotation` | `CutoffTurns.turn` |
| `star_star`, `star_rot` | the laws of the same name, for one field |
| `periods`, `cells`, `positive`, `many` | stay (`Remaining`) |

**Translations without an estimate.** `a n → 0`; the grids need not contain each other. The values at cutoff `n` are continuous in each test function, and they converge for all test functions with supports in fixed separate
compact sets. By Banach-Steinhaus, one slot after the other, they are then equicontinuous, uniformly in `n`. So the error between a vector and the nearest grid vector tends to zero. No bound uniform in `n` is a hypothesis.

**Two lattices.** `CutoffLaws` holds for the lattice of the notes (Translations §§1-3, with the averaged scalar) and is meant to hold for the lattice of `Paper.Target` too, if a test function is summed over its translates by
periods, with the signs of the seams. `CutoffTurns.turn` holds for the lattice of the notes only (Hierarchy §4; Translations §3). In `Paper.Target` the field strength is one forward plaquette, so a right angle maps it to another
plaquette, and the identity holds up to an error only. For that lattice `FirstFromCutoff` gives seven clauses, and `rotation` stays a statement about the limit. `star_star` and `star_rot` are exact there for the labels of the
target: with `targetOps`, `star` is an involution and `star (rot (A,B) v) = rot (A',B') (star v)` by the matrices (checked by hand, not in Lean), so both are the field of the label zero.

**Not at a finite cutoff.** `positive`: Reflection §1 has it for the cutoff limit, with an error (1) before. `many`: Operators (11) is stated after the cutoff limit.

This file has definitions, and the composition, which only collects the clauses.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **A sequence of cutoffs at one period.** `a n` is the spacing of the grid, `A n` the algebra of the observables, `E n` the expectation value, and `Φ n v f` the renormalized field `v`, smeared with `f`, with its scalar part. -/
structure Cutoffs (V : Type) [AddCommGroup V] [Module ℂ V] where
  a : ℕ → ℝ
  A : ℕ → Type
  [ring : ∀ n, Ring (A n)]
  [algebra : ∀ n, Algebra ℂ (A n)]
  E : ∀ n, A n →ₗ[ℂ] ℂ
  Φ : ∀ n, V →ₗ[ℂ] Test →ₗ[ℂ] A n
attribute [instance] Cutoffs.ring Cutoffs.algebra

/-- The value of a word at the cutoff `n`: the expectation value of the ordered product of its fields. -/
def Cutoffs.value (F : Cutoffs V) (n : ℕ) (w : Word V) : ℂ := F.E n (w.map fun e => F.Φ n e.1 e.2).prod

/-- **The finite identities, and the limit.** `d` is the period, `S` the values after the cutoff limit. -/
structure CutoffLaws (o : Ops V) (d : ℝ) (F : Cutoffs V) (S : Word V → ℂ) : Prop where
  positive : ∀ n, 0 < F.a n
  spacing : Tendsto F.a atTop (𝓝 0)
  /-- `E` is divided by the integral without fields, which is not zero. -/
  one : ∀ n, F.E n 1 = 1
  /-- A bosonic field commutes with every field, and two fermionic fields anticommute (Grassmann variables). -/
  even : ∀ n v v' f f', o.par v = v → F.Φ n v f * F.Φ n v' f' = F.Φ n v' f' * F.Φ n v f
  odd : ∀ n v v' f f', o.par v = -v → o.par v' = -v' → F.Φ n v f * F.Φ n v' f' = -(F.Φ n v' f' * F.Φ n v f)
  /-- Antiperiodic in all four directions. -/
  seam : ∀ n (μ : Fin 4) v (f f' : Test), (∀ x : Space, f' (x + d • EuclideanSpace.single μ 1) = f x) → F.Φ n v f' = F.Φ n (o.par v) f
  /-- The translations of the grid are changes of variables which keep `E`. -/
  grid : ∀ n (m : Fin 4 → ℤ), ∃ τ : F.A n →ₐ[ℂ] F.A n, (∀ x, F.E n (τ x) = F.E n x) ∧
    ∀ v (f f' : Test), (∀ x : Space, f' (x + F.a n • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space)) = f x) → τ (F.Φ n v f) = F.Φ n v f'
  /-- At a fixed cutoff a smeared field is a sum over the sites, so its values are continuous in the test function. Nothing is said about uniformity in `n`. -/
  continuous : ∀ n v x y, Continuous fun f : Test => F.E n (x * F.Φ n v f * y)
  /-- **The cutoff limit at a fixed period** (Limits §3; Step 14). It is asked for all labels at each period, while the notes fix the labels first and then take long periods. One satisfies it with cut data: at the period `i`,
  `Φ n v` is the field of the part of `v` of dimension at most `D i`, and `D i → ∞` so slowly that the notes apply to these labels. The parity, the rotations and the adjoint keep the dimension, so the finite identities stay true;
  positivity holds for the cut data too, and `many` and the limit of long periods speak about given labels, which are not cut in the end. -/
  limit : ∀ w, Separate d w → Tendsto (fun n => F.value n w) atTop (𝓝 (S w))

/-- **The laws of the right angles and of the adjoint labels**, for a lattice whose fields are mapped to each other by all signed permutations of the axes. -/
structure CutoffTurns (o : Ops V) (F : Cutoffs V) : Prop where
  turn : ∀ n (A B : SL2), RightAngle A B → ∃ ρ : F.A n →ₐ[ℂ] F.A n, (∀ x, F.E n (ρ x) = F.E n x) ∧
    ∀ v (f f' : Test), (∀ x x' : Space, quaternion x' = A.val * quaternion x * B.valᵀ → f' x' = f x) → ρ (F.Φ n v f) = F.Φ n (o.rot (A,B) v) f'
  star_star : ∀ n v f, F.Φ n (o.star (o.star v) - v) f = 0
  star_rot : ∀ n (A B A' B' : SL2), RightAngle A B → IsConj B A' → IsConj A B' → ∀ v f, F.Φ n (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v)) f = 0

/-- Seven clauses of `PeriodicLaws`, for one period. -/
structure FirstLaws (o : Ops V) (d : ℝ) (S : Word V → ℂ) : Prop where
  empty : S [] = 1
  linear_label : ∀ (u u' : Word V) (z : ℂ) v v' f, Separate d (u ++ (v,f) :: u') → S (u ++ (z • v + v', f) :: u') = z * S (u ++ (v,f) :: u') + S (u ++ (v',f) :: u')
  linear_test : ∀ (u u' : Word V) (z : ℂ) v f f', Separate d (u ++ (v,f) :: u') → Separate d (u ++ (v,f') :: u') →
    S (u ++ (v, z • f + f') :: u') = z * S (u ++ (v,f) :: u') + S (u ++ (v,f') :: u')
  even : ∀ (u u' : Word V) e e', Separate d (u ++ e :: e' :: u') → o.par e.1 = e.1 → S (u ++ e' :: e :: u') = S (u ++ e :: e' :: u')
  odd : ∀ (u u' : Word V) e e', Separate d (u ++ e :: e' :: u') → o.par e.1 = -e.1 → o.par e'.1 = -e'.1 → S (u ++ e' :: e :: u') = -S (u ++ e :: e' :: u')
  seam : ∀ (u u' : Word V) (μ : Fin 4) v f f', Separate d (u ++ (v,f) :: u') → (∀ x : Space, f' (x + d • EuclideanSpace.single μ 1) = f x) → S (u ++ (v,f') :: u') = S (u ++ (o.par v, f) :: u')
  translation : ∀ (a : Space) (w w' : Word V), Separate d w → List.Forall₂ (fun e e' => e'.1 = e.1 ∧ ∀ x : Space, e'.2 (x + a) = e.2 x) w w' → S w' = S w

/-- Three more clauses, for one period. -/
structure TurnLaws (o : Ops V) (d : ℝ) (S : Word V → ℂ) : Prop where
  rotation : ∀ A B : SL2, RightAngle A B → ∀ w w' : Word V, Separate d w → Turned o A B w w' → S w' = S w
  star_star : ∀ v, NullAt d S (o.star (o.star v) - v)
  star_rot : ∀ A B A' B' : SL2, RightAngle A B → IsConj B A' → IsConj A B' → ∀ v, NullAt d S (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v))

/-- The four clauses of `PeriodicLaws` that stay: two choices, positivity and the estimate. -/
structure Remaining (o : Ops V) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ) : Prop where
  periods : Tendsto d atTop atTop
  cells : ∃ ℓ > 0, ∀ᶠ i in atTop, ∃ H : ℕ, d i = 2 * H * ℓ
  positive : ∀ i n (c : Fin n → ℂ) (w w' : Fin n → Word V), (∀ k, Separate (d i) (w k) ∧ ∀ e ∈ w k, ∀ x ∈ tsupport e.2, -(d i / 2) < x 3 ∧ x 3 < 0) →
    (∀ k, Reflected o (w k) (w' k)) → ∃ r : ℝ, 0 ≤ r ∧ ∑ k, ∑ l, conj (c k) * c l * S i (w' k ++ w l) = r
  many : ∀ A : Finset V, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ i in atTop, ∀ (ε : ℝ) (w : Word V), 0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (d i) ε w →
    (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ d i / 2) →
      ‖S i w‖ ≤ Real.exp (C * d i ^ 4) * (w.map fun e => C / ε ^ K * (Finset.range (j+1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod

/-! ## The closed statements -/

/-- **The first seven clauses from finite cutoffs.** For both lattices. The period need not be positive. -/
def FirstFromCutoff : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℝ) (F : Cutoffs V) (S : Word V → ℂ), CutoffLaws o d F S → FirstLaws o d S

/-- **The right angles and the adjoint labels.** -/
def TurnsFromCutoff : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℝ) (F : Cutoffs V) (S : Word V → ℂ), CutoffLaws o d F S → CutoffTurns o F → TurnLaws o d S

/-- **`PeriodicLaws` from finite cutoffs**, for a lattice with exact right angles. -/
def PeriodicFromCutoff : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (d : ℕ → ℝ) (F : ℕ → Cutoffs V) (S : ℕ → Word V → ℂ),
    (∀ i, CutoffLaws o (d i) (F i) (S i)) → (∀ i, CutoffTurns o (F i)) → Remaining o d S → PeriodicLaws o d S

/-! ## The composition -/

/-- For a lattice without exact right angles, `t` comes from the limit. -/
theorem periodicLaws_of_parts {o : Ops V} {d : ℕ → ℝ} {S : ℕ → Word V → ℂ} (f : ∀ i, FirstLaws o (d i) (S i)) (t : ∀ i, TurnLaws o (d i) (S i)) (r : Remaining o d S) : PeriodicLaws o d S where
  periods := r.periods
  cells := r.cells
  empty i := (f i).empty
  linear_label i := (f i).linear_label
  linear_test i := (f i).linear_test
  even i := (f i).even
  odd i := (f i).odd
  seam i := (f i).seam
  translation i := (f i).translation
  rotation i := (t i).rotation
  positive := r.positive
  star_star i := (t i).star_star
  star_rot i := (t i).star_rot
  many := r.many

theorem periodicFromCutoff_of (h₁ : FirstFromCutoff) (h₂ : TurnsFromCutoff) : PeriodicFromCutoff :=
  fun V _ _ o d F S c t r => periodicLaws_of_parts (fun i => h₁ V o (d i) (F i) (S i) (c i)) (fun i => h₂ V o (d i) (F i) (S i) (c i) (t i)) r

end
end TargetReconstruction
