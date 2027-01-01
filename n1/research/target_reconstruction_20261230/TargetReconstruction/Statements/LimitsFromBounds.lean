import TargetReconstruction.Statements.OneLattice
import TargetReconstruction.Statements.LabelSection

/-!
# Limits from bounds: statements (Steps 14 and 15)

`OneLatticeInputs` assumes that correlations converge, twice: `cutoffs` (the cutoff, at each period) and `words.limit` (the periods). The paper gets both limits from bounds, by passing to subsequences. Here nothing is assumed to converge.

* `LimitsFromBounds`: at each period and for each word the values are bounded in the cutoff. Then one sequence of cutoffs serves all periods and words, and a subsequence of the periods serves all words. **Closed; not proved here.**
* `BoundInputs` is the list of inputs in this form, and `RootFromBounds` the root for it. `rootFromBounds_of` derives the root from `LimitsFromBounds`, `FieldsFromRaw` and `RootFromOneLattice`.

**The order of the choices.** The labels in infinite volume are the raw labels modulo those that vanish in the limit `W`. So `V`, the action of all rotations on `V`, and the variations come after `W`, and `W` comes after the subsequences. The list has two parts for this reason.
1. `RawArray`, `words`, `laws`: raw labels on the finite lattices, with the finite group of the lifted right angles and the adjoint. The periods, the coupling and the cutoffs are given before.
2. `rest`: for *each* limit `W` that some subsequences give, the data in infinite volume exist (`Continuum`).

**Is `rest` true along each subsequence?** On paper, yes. The choices that cannot be made for a sequence given in advance are the coupling, the cutoffs and the periods with bounded deficits, which give vacuum energy zero (Schedule symmetry §6: "For a sequence that is given in advance we do not know `e = 0`"). They are made
before part 1, and a subsequence keeps them. In particular `flux` holds along each subsequence (Schedule symmetry §6, "The value of `e`"): at a fixed period the limits along all subsequences of the cutoffs have the same number `e`. All later theorems of the notes hold along subsequences, and where a proof takes a further subsequence (short distances, for instance), `W` is the same. All clauses of `Continuum` speak about `W` only.
`periods`, `cells`, `sites`, `coupling`, `blocks`, `bounded` and `many` pass to subsequences.

**The argument for `LimitsFromBounds`, on paper.**
1. *Cutoffs.* At a finite cutoff a value is multilinear in the test functions, and continuous in each one, because it is a finite sum over the sites (`CutoffLaws.continuous`). Fix compact sets with positive distances on the torus as supports. The test functions with support in one of them form a complete metric space, which is separable. Fix all
test functions but one. By the bound and Baire's theorem the values are equicontinuous in the last one. Take a diagonal sequence for countably many words: labels from a countable set that spans `R`, supports that are finite unions of rational cubes, test functions from dense countable sets, and all periods.
Then replace the test functions by arbitrary ones, one after the other. Each time the equicontinuity in this one test function is enough. So a bound for each word is enough. No order of a seminorm is needed, and no uniformity in the word.
2. *Periods.* **No bound that is uniform in the period is assumed.** It follows: the limits `S m` satisfy all clauses of `PeriodicLaws`, seven by `TargetCutoffs` and `FirstFromCutoff`, the others by `laws`. For `PeriodicLaws` the proof of `RightAnglesFromPeriods` contains a bound that holds for all long periods (from `many` and
reflection positivity), for fields that lie inside cells of side `ℓ`. An arbitrary word with disjoint supports reduces to this case: cut the test functions into pieces with small supports, and move each word of pieces so that no support meets a wall. Then a diagonal sequence exists as in 1.
3. *One technical point.* `PeriodicLaws` needs an action of all of `SL2 × SL2` on the labels, and `R` has only the finite group. So replace `R` by the polynomial maps `f : SL2 × SL2 → R` with `f (h g) = turn h • f g` for right angles `h`. The rotations act by right translation, the adjoint by `(θ f)(A,B) = θ • f (conj B, conj A)`, and `f ↦ f 1` is a map onto `R` that commutes
with the right angles and with `θ`. The values of a word of maps are those of the values at `1`. `PeriodicLaws` asks for the invariance under right angles only.

**What is an estimate, and is not proved:** `words` (Step 14; with cut fields at each period, as at `CutoffLaws.limit`), `laws.many` (Operators (11)), `bounded` (the correlations of the target, uniform in the period), and in `Continuum` the clauses `momentum`, `variation`, `laws`, `flux`, `interaction`. `laws.rotation` is true in the limit only, since one forward plaquette has no exact right angles.
`laws.reflection` needs the comparison with the auxiliary integral (Step 5; `Statements/Auxiliary.lean`). For all of them the source is *paper*, and the notes have them for their own lattice.

**What this list does not do.** It finishes no step. The clauses `cutoffs` and `words.limit` are gone. In exchange `laws` and `rest` are asked for all limits instead of one, and the raw labels must carry the right angles and the adjoint as an exact action of a finite group (packet 201, §1; *paper*). `bounded` stays: a bound for each word does not give one order of a seminorm for a whole tail of periods. (With the weaker bound of Guo's
#2321 in its place nothing here would change.)

**Is it empty?** `rest` asks something, because by `LimitsFromBounds` there is a limit `W`. The raw array alone is no strong condition: `Φ = 0` satisfies `words` and `laws`, up to `target` and `blocks`, which exclude it unless `Z = 0`. With `Z = 0` the clause `interaction` fails.

**No circle.** `LimitsFromBounds` must not use the cone, all rotations in infinite volume, `RightAngles`, or a vacuum value. The bound in 2. comes before these.

**Credit.** Guo's `ProductEstimates.compact` (#2358) extracts one sequence of cutoffs for all periods, for the labels of the target and ordered products, from a bound with seminorms. `RawArray` is `RawFields` without its limits; its group is that of packet 201, `actual-periodic-quotient-equivariant-section.md`, §1.

This file has definitions only, except for the composition.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

/-! ## Before the limit -/

/-- **Lattice fields with raw labels, at all periods and cutoffs.** On paper a raw label is a polynomial in the lattice fields and their differences, before one divides by the labels that vanish in the limit. The group `E` is finite; it is generated by the lifted right angles
`turn (A,B)` and the adjoint `θ`. The fields may be cut to labels of bounded dimension at the period `p m`, as at `RawFields`. Nothing here is a limit. -/
structure RawArray (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (Z : ℕ → ℕ → Matrix Field Field ℂ) where
  R : Type
  E : Type
  [group : AddCommGroup R]
  [module : Module ℂ R]
  [mul : Group E]
  [finite : Finite E]
  [action : DistribMulAction E R]
  countable : ∃ b : ℕ → R, Submodule.span ℂ (Set.range b) = ⊤
  s : E →* (ℂ ≃+* ℂ)
  semilinear : ∀ (g : E) (z : ℂ) (r : R), g • (z • r) = s g z • g • r
  /-- The lifted right angles. Only the values at `RightAngle A B` have a meaning. -/
  turn : SL2 × SL2 → E
  turn_mul : ∀ A B A' B' : SL2, RightAngle A B → RightAngle A' B' → turn (A * A', B * B') = turn (A,B) * turn (A',B')
  turn_linear : ∀ A B : SL2, RightAngle A B → s (turn (A,B)) = 1
  /-- The adjoint with the reflection of the time. -/
  θ : E
  θ_conj : ∀ z, s θ z = conj z
  θ_sq : θ * θ = 1
  θ_turn : ∀ A B A' B' : SL2, RightAngle A B → IsConj B A' → IsConj A B' → θ * turn (A,B) = turn (A',B') * θ
  /-- The fields. The clauses are those of `SiteFields`; the parity is `turn (-1,-1)`. -/
  Φ : ∀ m n, R →ₗ[ℂ] (Lattice (N m n) → GaugeField (N m n * 2) → Grassmann (N m n))
  tame : ∀ m n r x (l : Grassmann (N m n) →ₗ[ℂ] ℂ), Measurable (fun U => l (Φ m n r x U)) ∧ ∃ C, ∀ U, ‖l (Φ m n r x U)‖ ≤ C
  parity : ∀ m n r x U, Φ m n (turn (-1,-1) • r) x U = gluinoParity (Φ m n r x U)
  step : ∀ m n μ r x U, stepGluino μ (Φ m n r x (stepLinks μ U)) = open Classical in Φ m n (if AtSeam μ x then turn (-1,-1) • r else r) (x + unitStep μ) U
  /-- The raw labels of the target, with their time factors. -/
  b : (Field → ℂ) →ₗ[ℂ] R
  stable : ∀ (g : E) u, ∃ u', g • b u = b u'
  target : ∀ m n l x U, Φ m n (b (Pi.single l 1)) x U = ∑ k, Z m n l k • latticeField x U k
attribute [instance] RawArray.group RawArray.module RawArray.mul RawArray.finite RawArray.action

variable {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Field Field ℂ}

/-- The value of a word of raw labels at the period `p m` and the cutoff `n`; the formula of `SiteFields.value`. -/
def RawArray.value (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m n : ℕ) (w : Word X.R) : ℂ :=
  expectation (β m n) c fun U => (w.map fun e => ∑ x : Lattice (N m n), ((p m / N m n : ℝ) : ℂ)^4 •
    (wrapped (p m) true e.2 (position (p m / N m n) x) • X.Φ m n e.1 x U + wrapped (p m) false e.2 (position (p m / N m n) x) • X.Φ m n (X.turn (-1,-1) • e.1) x U)).prod

/-- **The bound (Step 14).** At a fixed period the values of one word stay bounded when the cutoff is removed. The bound may depend on everything: the period, the labels, the test functions. -/
def RawArray.Bounded (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) : Prop :=
  ∀ m w, Separate (p m) w → ∃ B : ℝ, ∀ᶠ n in atTop, ‖X.value c β m n w‖ ≤ B

/-- `S` is the limit along the cutoffs `φ n`, at every period. -/
def RawArray.CutoffLimit (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (φ : ℕ → ℕ) (S : ℕ → Word X.R → ℂ) : Prop :=
  ∀ m w, Separate (p m) w → Tendsto (fun n => X.value c β m (φ n) w) atTop (𝓝 (S m w))

/-- **What is asked of each limit of the cutoffs.** The clauses are `rotation`, `reflection` and `many` of `RawFields`. -/
structure RawArray.Laws (X : RawArray p N Z) (S : ℕ → Word X.R → ℂ) : Prop where
  rotation : ∀ m (A B : SL2), RightAngle A B → ∀ w w' : Word X.R, Separate (p m) w →
    List.Forall₂ (fun e e' => e'.1 = X.turn (A,B) • e.1 ∧ ∀ x x' : Space, quaternion x' = A.val * quaternion x * B.valᵀ → e'.2 x' = e.2 x) w w' → S m w' = S m w
  reflection : ∀ m k (a : Fin k → ℂ) (w w' : Fin k → Word X.R),
    (∀ i, Separate (p m) (w i) ∧ ∀ e ∈ w i, ∀ x ∈ tsupport e.2, -(p m / 2) < x 3 ∧ x 3 < 0) →
    (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x)) (w i) (w' i).reverse) → ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ l, conj (a i) * a l * S m (w' i ++ w l) = r
  many : ∀ A : Finset X.R, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word X.R), 0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
    (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
      ‖S m w‖ ≤ Real.exp (C * p m ^ 4) * (w.map fun e => C / ε ^ K * (Finset.range (j+1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod

/-! ## The limit -/

/-- `W` is the limit of the periods `p (ψ i)`, for words with disjoint supports. -/
def PeriodLimit {R : Type} (ψ : ℕ → ℕ) (S : ℕ → Word R → ℂ) (W : Word R → ℂ) : Prop :=
  ∀ w, Disjoined w → Tendsto (fun i => S (ψ i) w) atTop (𝓝 (W w))

/-- **Limits from bounds.** There are one sequence of cutoffs for all periods and one subsequence of periods along which all words converge. **Closed; not proved here.** -/
def LimitsFromBounds : Prop :=
  ∀ (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ) (X : RawArray p N Z),
    IsCutoff c → (∀ m, 0 < p m) → (∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) → Tendsto p atTop atTop → (∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ) →
    X.Bounded c β → (∀ φ S, StrictMono φ → X.CutoffLimit c β φ S → X.Laws S) →
      ∃ φ ψ S W, StrictMono φ ∧ StrictMono ψ ∧ X.CutoffLimit c β φ S ∧ PeriodLimit ψ S W

/-- **What is asked of one limit `W`**, after the subsequences. `V` are the labels in infinite volume: on paper the raw labels modulo those that vanish in `W`. So `V` and the operations on it depend on `W`. The other clauses are those of `OneLatticeInputs`. -/
structure Continuum (X : RawArray p N Z) (W : Word X.R → ℂ) where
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
  R : Fin 4 → V
  n : Fin 4 → Fin 4 → V → ℂ
  π : X.R →ₗ[ℂ] V
  onto : Function.Surjective π
  /-- The labels that vanish in the limit are stable under the right angles and the adjoint. -/
  kernel : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0
  rot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A,B) • r) = o.rot (A,B) (π r)
  star : ∀ r, π (X.θ • r) = o.star (π r)
  label : ∀ u, π (X.b u) = timed j u
  faithful : ∀ u, timed j u = 0 → X.b u = 0
  /-- The limit, for labels in `V`. -/
  W' : Word V → ℂ
  limit : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w
  momentum : Momentum W'
  variation : VariationLaws o (pointsOf W') j d δ z y R n
  labels : TargetLabels o o' j
  laws : LabelLaws (pointsOf W') j d δ (fun α => o.adjointVariation (δ α)) z y w
  flux : UpperFluxLaws o (pointsOf W') j δ z y
  interaction : ShortDistance o (pointsOf W') j
attribute [instance] Continuum.group Continuum.module

/-- **Inputs without convergence.** The coupling and the periods are chosen first. The bounds, and the laws of the limits, are asked for the whole array; `rest` is asked for each limit of words, along whatever subsequences it is taken. -/
structure BoundInputs where
  c : SU2 → ℝ
  p : ℕ → ℝ
  N : ℕ → ℕ → ℕ+
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ
  /-- Choices (Steps 13 to 15, *paper*). -/
  cutoff : IsCutoff c
  period : ∀ m, 0 < p m
  periods : Tendsto p atTop atTop
  cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ
  sites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop
  coupling : ∀ m, Tendsto (β m) atTop atTop
  blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0
  /-- The clause `bounded` of `LatticeLimit`. -/
  bounded : ∀ k l (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k → ∃ (B : ℝ) (s : Finset (ℕ × ℕ)),
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ f : 𝓢(Fin k → Space, ℂ), tsupport f ⊆ K →
      ‖latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l f‖ ≤ B * s.sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) f
  X : RawArray p N Z
  /-- Step 14. -/
  words : X.Bounded c β
  /-- Steps 5, 14, 17. -/
  laws : ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S → X.Laws S
  /-- Steps 17, 22, 26, 27, 30. -/
  rest : ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W → Nonempty (Continuum X W)

/-- **The root without convergence.** -/
def RootFromBounds : Prop := Nonempty BoundInputs → Paper.SuperYangMills

/-! ## The composition -/

private lemma quatFlip' (x : Space) : quaternion (flip x) = -star (quaternion x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> 
    simp [quaternion, pauli, Matrix.star_apply, flip, Fin.sum_univ_three, Fin.ext_iff] <;> ring

private theorem unitConj {A B : SL2} (h : A.val ∈ unitaryGroup (Fin 2) ℂ) (e : IsConj A B) : B.val ∈ unitaryGroup (Fin 2) ℂ := by
  rw [show B.val = _ from e, Matrix.mem_unitaryGroup_iff]
  ext i j
  have k := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => conj (M i j)) (Matrix.mem_unitaryGroup_iff.mp h)
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, apply_ite] using k

private theorem right : RightAngle (-1) (-1) := by
  have e : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
  exact ⟨e, e, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩

theorem RightAngle.swap {A B A' B' : SL2} (h : RightAngle A B) (e : IsConj B A') (e' : IsConj A B') : RightAngle A' B' := by
  obtain ⟨a, b, R, hR, h01⟩ := h
  let s : Fin 4 → ℝ := fun μ => if μ = 3 then -1 else 1
  refine ⟨unitConj b e, unitConj a e', Matrix.of fun μ ν => s μ * R μ ν * s ν, fun y => ?_, fun μ ν => ?_⟩
  · have hf : (WithLp.toLp 2 ((Matrix.of fun μ ν => s μ * R μ ν * s ν) *ᵥ y.ofLp) : Space) = flip (WithLp.toLp 2 (R *ᵥ (flip y).ofLp)) := by
      ext μ
      fin_cases μ <;> simp [s, flip, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
    rw [hf, quatFlip', hR, quatFlip', show A'.val = _ from e, show B'.val = _ from e', star_mul, star_mul, star_neg, star_star]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rfl
  · have hs : ∀ κ, s κ = 1 ∨ s κ = -1 := fun κ => by by_cases h : κ = 3 <;> simp [s, h]
    rcases hs μ with h | h <;> rcases hs ν with h' | h' <;> rcases h01 μ ν with k | k | k <;> simp [h, h', k]

/-- The thinned array, with the operations of one limit. -/
def Continuum.raw {X : RawArray p N Z} {W : Word X.R → ℂ} (Y : Continuum X W) {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} (hψ : StrictMono ψ) (hS : X.CutoffLimit c β φ S) (h : X.Laws S) :
    RawFields Y.o (timed Y.j) c (fun m => p (ψ m)) (fun m n => N (ψ m) (φ n)) (fun m n => β (ψ m) (φ n)) (fun m n => Z (ψ m) (φ n)) where
  R := X.R
  E := X.E
  s := X.s
  semilinear := X.semilinear
  π := Y.π
  onto := Y.onto
  kernel := Y.kernel
  P := X.turn (-1,-1)
  par := Y.rot _ _ right
  Φ m n := X.Φ (ψ m) (φ n)
  tame m n := X.tame (ψ m) (φ n)
  parity m n := X.parity (ψ m) (φ n)
  step m n := X.step (ψ m) (φ n)
  b := X.b
  label := Y.label
  faithful := Y.faithful
  stable := X.stable
  target m n := X.target (ψ m) (φ n)
  S m := S (ψ m)
  cutoffs m := hS (ψ m)
  rotation A B hAB := ⟨X.turn (A,B), Y.rot A B hAB, fun m => h.rotation (ψ m) A B hAB⟩
  reflection := ⟨X.θ, Y.star, fun m => h.reflection (ψ m)⟩
  many A := by
    obtain ⟨C, K, j, hC⟩ := h.many A
    exact ⟨C, K, j, hψ.tendsto_atTop.eventually hC⟩

theorem rootFromBounds_of (l : LimitsFromBounds) (f : FieldsFromRaw) (r : RootFromOneLattice) : RootFromBounds := by
  rintro ⟨I⟩
  obtain ⟨φ, ψ, S, W, hφ, hψ, hS, hW⟩ := l I.c I.p I.N I.β I.Z I.X I.cutoff I.period I.sites I.periods I.cells I.words I.laws
  obtain ⟨Y⟩ := I.rest φ ψ S W hφ hψ hS hW
  have ss : ∀ v, Y.o.star (Y.o.star v) = v := fun v => by
    obtain ⟨q, rfl⟩ := Y.onto v
    rw [← Y.star, ← Y.star, smul_smul, I.X.θ_sq, one_smul]
  have sr : ∀ A B A' B' : SL2, RightAngle A B → IsConj B A' → IsConj A B' → ∀ v, Y.o.star (Y.o.rot (A,B) v) = Y.o.rot (A',B') (Y.o.star v) := fun A B A' B' h e e' v => by
    obtain ⟨q, rfl⟩ := Y.onto v
    rw [← Y.rot A B h, ← Y.star, ← Y.star, ← Y.rot A' B' (h.swap e e'), smul_smul, smul_smul, I.X.θ_turn A B A' B' h e e']
  have hp := I.periods.comp hψ.tendsto_atTop
  obtain ⟨σ, -, F, C, -, -, hT, hC, ht, hR, hw⟩ := f Y.V Y.o (timed Y.j) I.c _ _ _ _ ss sr hp
    (I.cells.imp fun ℓ h => ⟨h.1, hψ.tendsto_atTop.eventually h.2⟩) (Y.raw hψ hS (I.laws φ S hφ hS))
  refine r ⟨{
    V := Y.V, o := Y.o, o' := Y.o', j := Y.j, d := Y.d, δ := Y.δ, z := Y.z, y := Y.y, w := Y.w, W := Y.W', c := I.c
    p := fun m => I.p (ψ m), N := fun m n => I.N (ψ m) (φ n), β := fun m n => I.β (ψ m) (φ n), Z := fun m n => I.Z (ψ m) (φ n)
    F := F, C := C, R := Y.R, n := Y.n
    countable := ?_
    cutoff := I.cutoff
    period := fun m => I.period (ψ m)
    sites := fun m => (I.sites (ψ m)).comp hφ.tendsto_atTop
    coupling := fun m => (I.coupling (ψ m)).comp hφ.tendsto_atTop
    blocks := fun m n => I.blocks (ψ m) (φ n)
    target := hT, cutoffs := hC
    bounded := fun k l K hK hK' => ?_
    turns := ht, remaining := hR
    words := ⟨hw Y.W' fun w h => ?_, Y.momentum⟩
    variation := Y.variation, labels := Y.labels, laws := Y.laws, flux := Y.flux, interaction := Y.interaction }⟩
  · obtain ⟨b, hb⟩ := I.X.countable
    refine ⟨Y.π ∘ b, ?_⟩
    rw [Set.range_comp, Submodule.span_image, hb, Submodule.map_top, LinearMap.range_eq_top.2 Y.onto]
  · obtain ⟨B, s, h⟩ := I.bounded k l K hK hK'
    exact ⟨B, s, (hψ.tendsto_atTop.eventually h).mono fun m h => hφ.tendsto_atTop.eventually h⟩
  · exact (Y.limit w h).symm ▸ hW w h

end
end TargetReconstruction
