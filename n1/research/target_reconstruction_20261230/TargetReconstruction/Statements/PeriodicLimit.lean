import TargetReconstruction.Statements.RotationFromStress

/-!
# The right angles from the correlations at a fixed period: statements (Steps 15, 18, 20)

`RightAnglesFromPeriods` says: if the correlations on tori with the periods `d i → ∞`, after the cutoff limit at each period, satisfy the exact laws of the lattice and one estimate for many separated fields, and if they
converge to functions `G`, then `G` satisfies `RightAngles`. In particular the energy bounds `RightAngles.bound` (Step 20) follow from the estimate for many fields by reflections (the chessboard estimate).
This is a closed statement. It contains no lattice, no cutoff and no renormalization group. **It is not proved here.** The hypotheses are not proved either.

**Order of the limits.** First the cutoff is removed at a fixed period, then the period tends to infinity. `LatticeLimit` is written for this order: its `m` is the `i` here.

**Boundary conditions.** The gluino is antiperiodic in all four directions. So no direction is distinguished, the right angles map each torus to itself with its signs, and `rotation` is exact at a fixed period.
Positivity is stated for the direction 3 only. The other three directions follow by `rotation`.

| clause of `PeriodicLaws` | step of the paper | note of December (directory `overlap_adjoint_20261205`) |
|---|---|---|
| `periods`, `cells` | 14, 15: choice of the periods | Limits §3: `d = 3^i`, cells of side `3^k / 2^q` |
| `empty`, `linear_label`, `linear_test`, `even`, `odd`, `seam` | 14; the sign of `seam` is in 16 | exact at each cutoff |
| `translation` | 15, 17 | Translations §3: continuous translations at the cutoff limit, for the averaged scalar |
| `rotation` | 15; the action on the labels: 17 | Translations §3; Hierarchy §4 |
| `positive`, `star_star`, `star_rot` | 18 (a) | Reflection §1 and §5; Translations §3 for a plane that is not a plane of the grid |
| `many` | 14, 15 | Operators, Proposition 1 (11) |

| clause of `PointLimit` | step of the paper |
|---|---|
| `limit` | 15 (the limit exists), 17 (it is given by a function; as for `smooth`) |
| `smooth` | 17. For all labels we know of no written proof in this order: Operators, Lemma 2 (b) uses the cone and all rotations. A possible source without them is the smeared translation law, Schedule symmetry, Lemma 1 (b) |
| `null_rot`, `star_rot` for all rotations of the labels | 17 |

**No circle.** No clause uses Steps 19 to 30, a Hilbert space, the vacuum energy or the cone. A proof of `PointLimit.smooth` must not use `RightAngles`, or anything that is derived from it.

This file has definitions only.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The test functions have compact supports, which have the distance `ε` from each other on the torus of period `d`. A test function on `ℝ⁴` is read on the torus by the sum over its translates by periods. -/
def Apart (d ε : ℝ) (w : Word V) : Prop :=
  (∀ e ∈ w, HasCompactSupport e.2) ∧
    w.Pairwise fun e e' => ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport e'.2, ∀ n : Fin 4 → ℤ, ε ≤ ‖x - y - d • (WithLp.toLp 2 fun μ => (n μ : ℝ) : Space)‖

/-- Compact and disjoint supports on the torus of period `d`. -/
def Separate (d : ℝ) (w : Word V) : Prop := ∃ ε > 0, Apart d ε w

/-- The label `v` has the field zero beside all fields at other points of the torus. -/
def NullAt (d : ℝ) (S : Word V → ℂ) (v : V) : Prop :=
  ∀ (u u' : Word V) (f : Test), Separate d (u ++ (v,f) :: u') → S (u ++ (v,f) :: u') = 0

/-- `w'` is `w` turned by `(A,B)`: labels and test functions. -/
def Turned (o : Ops V) (A B : SL2) (w w' : Word V) : Prop :=
  List.Forall₂ (fun e e' => e'.1 = o.rot (A,B) e.1 ∧ ∀ x x' : Space, quaternion x' = A.val * quaternion x * B.valᵀ → e'.2 x' = e.2 x) w w'

/-- **The correlations at the periods `d i`, after the cutoff limit.** `S i w` is the value of the word `w` of smeared fields on the torus of period `d i`. Nothing is said about words whose supports meet on the torus. -/
structure PeriodicLaws (o : Ops V) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ) : Prop where
  periods : Tendsto d atTop atTop
  /-- Long periods are cut into an even number of cells of one fixed side. -/
  cells : ∃ ℓ > 0, ∀ᶠ i in atTop, ∃ H : ℕ, d i = 2 * H * ℓ
  empty : ∀ i, S i [] = 1
  linear_label : ∀ i (u u' : Word V) (z : ℂ) v v' f, Separate (d i) (u ++ (v,f) :: u') →
    S i (u ++ (z • v + v', f) :: u') = z * S i (u ++ (v,f) :: u') + S i (u ++ (v',f) :: u')
  linear_test : ∀ i (u u' : Word V) (z : ℂ) v f f', Separate (d i) (u ++ (v,f) :: u') → Separate (d i) (u ++ (v,f') :: u') →
    S i (u ++ (v, z • f + f') :: u') = z * S i (u ++ (v,f) :: u') + S i (u ++ (v,f') :: u')
  /-- Statistics: neighbours can be exchanged. -/
  even : ∀ i (u u' : Word V) e e', Separate (d i) (u ++ e :: e' :: u') → o.par e.1 = e.1 → S i (u ++ e' :: e :: u') = S i (u ++ e :: e' :: u')
  odd : ∀ i (u u' : Word V) e e', Separate (d i) (u ++ e :: e' :: u') → o.par e.1 = -e.1 → o.par e'.1 = -e'.1 → S i (u ++ e' :: e :: u') = -S i (u ++ e :: e' :: u')
  /-- **Antiperiodic in all four directions.** If one field is moved by a full period, its value changes by the sign of its parity. -/
  seam : ∀ i (u u' : Word V) (μ : Fin 4) v f f', Separate (d i) (u ++ (v,f) :: u') → (∀ x : Space, f' (x + d i • EuclideanSpace.single μ 1) = f x) →
    S i (u ++ (v,f') :: u') = S i (u ++ (o.par v, f) :: u')
  /-- All translations. The lattice has them for the vectors of its grid, and the limit of the cutoff for all vectors. -/
  translation : ∀ i (a : Space) (w w' : Word V), Separate (d i) w → List.Forall₂ (fun e e' => e'.1 = e.1 ∧ ∀ x : Space, e'.2 (x + a) = e.2 x) w w' → S i w' = S i w
  /-- The right angles. That the signed action of the lattice on the renormalized fields is `o.rot` is an input here, as in `RightAngles`. -/
  rotation : ∀ i (A B : SL2), RightAngle A B → ∀ w w' : Word V, Separate (d i) w → Turned o A B w w' → S i w' = S i w
  /-- **Reflection positivity on the torus**, for all words in the half `-d/2 < x₃ < 0`, in any order of times, of both parities. The matrix is real on the diagonal, so it is Hermitian. -/
  positive : ∀ i n (c : Fin n → ℂ) (w w' : Fin n → Word V), (∀ k, Separate (d i) (w k) ∧ ∀ e ∈ w k, ∀ x ∈ tsupport e.2, -(d i / 2) < x 3 ∧ x 3 < 0) →
    (∀ k, Reflected o (w k) (w' k)) → ∃ r : ℝ, 0 ≤ r ∧ ∑ k, ∑ l, conj (c k) * c l * S i (w' k ++ w l) = r
  /-- The reflection of the labels is an involution, and it is compatible with the right angles, up to labels whose field is zero. -/
  star_star : ∀ i v, NullAt (d i) (S i) (o.star (o.star v) - v)
  star_rot : ∀ i (A B A' B' : SL2), RightAngle A B → IsConj B A' → IsConj A B' → ∀ v, NullAt (d i) (S i) (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v))
  /-- **The estimate for many separated fields.** One factor for the volume, and one factor for each field. The constants depend on the finite set `A` of labels only: not on the number of fields, the distance `ε` or the
  period. The norms of the test functions are maxima of derivatives, without weights. This is the only estimate; it comes from the renormalization group.
  The note states it for fields before the scalar is averaged over translations; for the averaged scalar, which `translation` needs, each field changes by a number, and that this number is bounded
  uniformly in the period (Limits §3 (8) for one field) is not written in the notes. -/
  many : ∀ A : Finset V, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ i in atTop, ∀ (ε : ℝ) (w : Word V), 0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (d i) ε w →
    (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ d i / 2) →
      ‖S i w‖ ≤ Real.exp (C * d i ^ 4) * (w.map fun e => C / ε ^ K * (Finset.range (j+1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod

/-- Compact supports in disjoint intervals of time, in any order. -/
def Timed (w : Word V) : Prop :=
  (∀ e ∈ w, HasCompactSupport e.2) ∧ w.Pairwise fun e e' => (∀ x ∈ tsupport e.2, ∀ y ∈ tsupport e'.2, y 3 < x 3) ∨ ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport e'.2, x 3 < y 3

/-- **What does not follow from the correlations at a fixed period.** -/
structure PointLimit (o : Ops V) (G : Points V) (S : ℕ → Word V → ℂ) : Prop where
  /-- The correlations converge, and the limit is given by the functions `G`. This is asked only for fields at different times. -/
  limit : ∀ w, Timed w → Tendsto (fun i => S i w) atTop (𝓝 (value G w))
  /-- The functions are smooth at different points, also where some times are equal. -/
  smooth : ∀ k v, ContDiffOn ℝ ∞ (fun y => G k y v) {y | Function.Injective y}
  /-- Rotations of the labels that are no right angles do not occur on a torus. -/
  null_rot : ∀ g v, IsNull G v → IsNull G (o.rot g v)
  star_rot : ∀ A B A' B' : SL2, IsConj B A' → IsConj A B' → ∀ v, IsNull G (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v))

/-- **From the periods to infinite volume** (Steps 15, 18 (b), 20). `smooth`, `null_rot` and `star_rot` are in `PointLimit`. The other eleven clauses of `RightAngles` follow: `empty`,
`even`, `odd`, `translation`, `rotation`, `positive`, `real`, `bounded`, `null_star`, `star_star`, `bound`. -/
def RightAnglesFromPeriods : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (G : Points V) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ),
    PeriodicLaws o d S → PointLimit o G S → RightAngles o G

end
end TargetReconstruction
