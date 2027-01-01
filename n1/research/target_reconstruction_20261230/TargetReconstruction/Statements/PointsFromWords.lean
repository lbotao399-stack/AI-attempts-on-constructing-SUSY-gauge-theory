import TargetReconstruction.Statements.LabelsFromPeriods

/-!
# The functions at points from the smeared correlations: statements (Step 17, smoothness)

`PointLimit.smooth` asks that the correlations of *all* labels are smooth functions at different points. No note of December proves this in our order: Operators, Lemma 2 (b) uses the forward cone and all rotations. Here it is replaced by
an exact law of the smeared correlations, `Momentum`: the flux of four conserved currents around a field is the derivative of this field.

`PointsFromWords` says: if the correlations at the periods converge to a functional `W` on words with disjoint supports, and `W` satisfies `Momentum`, then the functions `pointsOf W`, which are *defined* from `W`, are smooth at different
points, and `W` is the integral against them. It is a closed statement: no lattice, no cutoff, no Hilbert space. **It is not proved here, and its hypotheses are not proved either.**

**`G` is no datum.** `pointsOf W` is the limit of the values of `W` on profiles that shrink to the points, and zero where there is no such limit. So nothing about points is assumed. All other laws speak about `pointsOf W`.

| clause of `WordLaws` | step of the paper | note of December (directory `overlap_adjoint_20261205`) |
|---|---|---|
| `limit` | 15 | Limits, §1 (Theorem, second item) and §4 (9), for all words with disjoint supports |
| `momentum` | 17 | Schedule symmetry, Theorem 1 (2), first line, by Lemma 1 (b); there `Θ` is the stress tensor, up to the sign. For all labels, and without a hypothesis on the vacuum energy |

The two clauses `null_rot` and `star_rot` of `PointLimit` are no inputs here: `LabelsFromPeriods` says that they follow from the other clauses. So the root needs two closed statements, `PointsFromWords` and `LabelsFromPeriods`.

**The argument, on paper.** The estimate `PeriodicLaws.many` has the form "for each finite set of labels there are `C`, `K`, `j` such that for all long periods, all `ε` and all words". By reflections (chessboard) the factor of the volume goes
away. So `W` is bounded on words with labels in a finite set by a product of norms with a *fixed* number `j` of derivatives. Take the labels of the word and the `Θ μ σ`. Each use of `momentum` removes one derivative from a test function
and adds one field `Θ μ σ` with a fixed test function in a new shell. The set of labels stays the same, so `j` stays the same. So derivatives of any order in the test functions cost no norm, and the functional is a smooth function.

**No circle.** A proof of `limit` or `momentum` must not use the forward cone, all rotations of the correlations, `RightAngles`, `PointLimit.smooth`, or anything derived from them. The law of the momentum in `StressLaws` is a statement
about `G` at points; in our order it comes after the smoothness, so it cannot be used here.

This file has definitions only, except for the composition.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap LineDeriv
noncomputable section

variable {V : Type}

/-- The test functions have compact and disjoint supports. -/
def Disjoined (w : Word V) : Prop :=
  (∀ e ∈ w, HasCompactSupport e.2) ∧ w.Pairwise fun e e' => Disjoint (tsupport e.2) (tsupport e'.2)

/-- A profile at the point `a`: it is not negative, its integral is one, and its support has the distance `r` from `a` at most. -/
def ProfileAt (r : ℝ) (a : Space) (η : Test) : Prop :=
  tsupport η ⊆ Metric.closedBall a r ∧ (∀ x, ∃ t : ℝ, 0 ≤ t ∧ η x = t) ∧ ∫ x, η x = 1

/-- `L` is the value of `W` at the points `y`: the limit of the values on all profiles that shrink to these points. -/
def IsPointValue (W : Word V → ℂ) {k : ℕ} (y : Fin k → Space) (v : Fin k → V) (L : ℂ) : Prop :=
  ∀ ε > 0, ∃ r > 0, ∀ η : Fin k → Test, (∀ i, ProfileAt r (y i) (η i)) → ‖W (List.ofFn fun i => (v i, η i)) - L‖ ≤ ε

variable [AddCommGroup V] [Module ℂ V]

open Classical in
/-- **The functions at different points, defined from the smeared correlations.** The value is zero if two points agree, or if the limits do not exist. -/
def pointsOf (W : Word V → ℂ) : Points V := fun _ y =>
  if h : Function.Injective y ∧ ∃ M : MultilinearMap ℂ (fun _ => V) ℂ, ∀ v, IsPointValue W y v (M v) then h.2.choose else 0

/-- **The smeared translation law.** There are labels `Θ μ σ` such that the flux of `Θ · σ` around one field of any label gives its derivative in the direction `σ`. The function `χ` is one near the support of this field, and
its support does not meet the supports of the others. That the flux does not depend on `χ` is contained in this. The `Θ μ σ` stand at the head of the word; on paper they are even, so the place does not matter. -/
def Momentum (W : Word V → ℂ) : Prop :=
  ∃ Θ : Fin 4 → Fin 4 → V, ∀ (u u' : Word V) (v : V) (f χ : Test) (σ : Fin 4), Disjoined (u ++ (v,f) :: u') → HasCompactSupport χ →
    (∀ x ∈ tsupport f, ∀ᶠ x' in 𝓝 x, χ x' = 1) → (∀ e ∈ u ++ u', Disjoint (tsupport χ) (tsupport e.2)) →
      ∑ μ, W ((Θ μ σ, ∂_{(EuclideanSpace.single μ 1 : Space)} χ) :: (u ++ (v,f) :: u')) = W (u ++ (v, ∂_{(EuclideanSpace.single σ 1 : Space)} f) :: u')

/-- **What does not follow from the correlations at a fixed period**, with the smeared translation law in place of the smoothness. -/
structure WordLaws (W : Word V → ℂ) (S : ℕ → Word V → ℂ) : Prop where
  /-- The correlations converge. This is asked for all words with disjoint supports, not only for fields at different times. -/
  limit : ∀ w, Disjoined w → Tendsto (fun i => S i w) atTop (𝓝 (W w))
  momentum : Momentum W

/-- **Smooth functions at different points**, for all labels, and `W` is the integral against them. -/
def PointsFromWords : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (o : Ops V) (W : Word V → ℂ) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ), PeriodicLaws o d S → WordLaws W S →
    (∀ k v, ContDiffOn ℝ ∞ (fun y => pointsOf W k y v) {y | Function.Injective y}) ∧ ∀ w, Disjoined w → W w = value (pointsOf W) w

/-- **Inputs with the smeared correlations.** The fields are those of `PeriodicInputs`, with the functional `W` in place of the functions `G` and `words` in place of `points`. All other clauses are the same, for `G = pointsOf W`. -/
structure WordInputs where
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
  /-- The correlations of all labels in infinite volume, for words with disjoint supports. -/
  W : Word V → ℂ
  c : SU2 → ℝ
  N : ℕ → ℕ → ℕ+
  a : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ
  p : ℕ → ℝ
  C : ℕ → Word V → ℂ
  R : Fin 4 → V
  n : Fin 4 → Fin 4 → V → ℂ
  countable : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤
  limit : LatticeLimit (pointsOf W) j c N a β Z
  periodic : PeriodicLaws o p C
  words : WordLaws W C
  variation : VariationLaws o (pointsOf W) j d δ z y R n
  labels : TargetLabels o o' j
  laws : LabelLaws (pointsOf W) j d δ (fun α => o.adjointVariation (δ α)) z y w
  flux : UpperFluxLaws o (pointsOf W) j δ z y
  interaction : ShortDistance o (pointsOf W) j
attribute [instance] WordInputs.group WordInputs.module

/-- **The root for the smeared correlations.** -/
def RootFromWords : Prop := Nonempty WordInputs → Paper.SuperYangMills

/-! ## The composition -/

omit [AddCommGroup V] [Module ℂ V] in
/-- Fields at different times have disjoint supports. -/
theorem Timed.disjoined {w : Word V} (h : Timed w) : Disjoined w :=
  ⟨h.1, h.2.imp fun {_ _} h => Set.disjoint_left.2 fun x hx hy => h.elim (fun h => lt_irrefl _ (h x hx x hy)) fun h => lt_irrefl _ (h x hx x hy)⟩

theorem WordLaws.toSmooth (h : PointsFromWords) {o : Ops V} {W : Word V → ℂ} {d : ℕ → ℝ} {S : ℕ → Word V → ℂ} (p : PeriodicLaws o d S) (l : WordLaws W S) :
    SmoothLimit (pointsOf W) S where
  limit := fun w hw => (h V o W d S p l).2 w hw.disjoined ▸ l.limit w hw.disjoined
  smooth := (h V o W d S p l).1

/-- `PeriodicInputs` with the functions `pointsOf W`. -/
def WordInputs.toPeriodic (X : WordInputs) (h : PointsFromWords) (l : LabelsFromPeriods) : PeriodicInputs where
  V := X.V
  o := X.o
  o' := X.o'
  j := X.j
  d := X.d
  δ := X.δ
  z := X.z
  y := X.y
  w := X.w
  G := pointsOf X.W
  c := X.c
  N := X.N
  a := X.a
  β := X.β
  Z := X.Z
  p := X.p
  C := X.C
  R := X.R
  n := X.n
  countable := X.countable
  limit := X.limit
  periodic := X.periodic
  points := l X.V X.o X.o' X.j X.d X.δ X.z X.y X.w _ X.R X.n X.p X.C X.periodic (X.words.toSmooth h X.periodic) X.variation X.labels X.laws X.flux
  variation := X.variation
  labels := X.labels
  laws := X.laws
  flux := X.flux
  interaction := X.interaction

theorem rootFromWords_of (h : PointsFromWords) (l : LabelsFromPeriods) (r : RootFromPeriods) : RootFromWords := fun ⟨X⟩ => r ⟨X.toPeriodic h l⟩

end
end TargetReconstruction
