import TargetReconstruction.Statements.OpenInputs

/-!
# Lattice fields made of bare polynomials: statements (Steps 14, 17)

`OpenInputs` contains the choice `X : RawArray p N Z`, the lattice fields for all labels. Nearly all clauses of `RawArray` are finite algebra on the lattice of `Paper.Target`. Here they are separated from the choice of numbers. **Nothing is proved here**, except for
the short composition at the end. No statement of this file finishes a step of the paper.

**Labels.** `Bare` is the space of the polynomials in finitely many link entries and gluino components on the infinite lattice `ℤ⁴`; the constants belong to it. The labels of the array are the sums `b u + ι v` of a label `u` of the target and a bare polynomial `v`.
* A label `v` has the field `bareField x U (mix m n v)`: the polynomial `mix m n v`, read at the site `x`. The linear map `mix m n` contains all numbers: renormalization, powers of the spacing, subtractions, and the scalar parts (multiples of `1`).
* A label `u` has the field of the target, `Z m n` times `Paper.latticeField`.

**Why two kinds of labels.** A right angle maps the forward plaquette of `Paper.latticeField` to a plaquette in another quadrant. If the target labels were polynomials, `mix` could not both commute with the right angles and have the values `Z` on them, unless the
fields `F λ` are zero. So the target labels turn as labels only (`labelTurn`), and the difference from polynomials that turn exactly is an estimate (`Reference`, `NullReference`).

**Every number of sites is allowed.** A polynomial is read by wrapping `ℤ⁴` around the periodic lattice, and the gluino is continued with its sign of the seam (`seamSign`). If the range is larger than the lattice, different letters may be read as the same variable.
So `step` and `tame` hold for every `N`, and no condition "`N` larger than the range" is needed. For an even `N` a right angle maps the window `(-N/2, N/2]` to itself only modulo `N`; this gives the signs of `AtQuarterSeam`, and in `bareValue` they cancel against `wrapped`.

**The statements.** All are closed.
* `BareArray`: bare polynomials with any `mix` that respects the parity, and any `Z` with two properties, give a `RawArray`. The properties: `Z` does not mix bosons and fermions, and its rows are antisymmetric in the two indices of the field strength, as the lattice fields are.
  Neither `Z` nor `mix` has to commute with the turns.
* `BareTurns`: if `mix` commutes with the right angles, words of bare labels have exactly the same value after a right angle, at each cutoff.
* `RotationFromReference`: the clause `rotation` of `RawArray.Laws`, for all labels, from a comparison (`Reference`).
* `ReferenceFromNull`: the comparison from a statement about the labels of the target only (`NullReference`).

**What stays open.** `NullReference`: there are a `mix` that commutes with the right angles and an equivariant map `ref` from the labels of the target to bare polynomials (in the notes: the clover in place of the forward plaquette) so that for every limit `S` of the cutoffs the label
`b u - ι (ref u)` is null: `S` vanishes on each word with separate supports that contains it; the other factors may be any labels, also other labels of the target. `ref` and `mix` are chosen before the limits.
The paper argument is upstream's packet 211, §§3, 4 (the same lattice and coupling, forward against reference clover). It is an estimate, conditional there on the source estimates that it names. The packet compares whole words of the target. By linearity `NullReference` is
equivalent to: in every word all labels `b u` may be replaced by `ι (ref u)`. So for words that contain also bare labels the comparison has to be made for those too. That the maps of the notes commute with the signed permutations is Reflection §5.

**Relation to `HasReference`** (`TargetReconstruction.WholeWords`). There the reference consists of any local fields that turn exactly. `Reference` is the case in which they are bare polynomials; lattice, coupling and numbers may differ from those of the array. So
on paper `NullReference → Reference → HasReference` (for the fields that belong to these labels; `ref` is first made antisymmetric in the indices of the field strength), and no converse is claimed. `Reference`, the weaker of the two here, is the premise of `RotationFromReference`. It does not use `HasReference` as its premise,
because there the existence of fields that turn exactly is again a hypothesis; here only numbers are chosen, and `BareTurns` proves the exact turn. The list `BareInputs` uses `NullReference`, since this is what the packet argues for, and it names no second lattice.

**Is it the conclusion in other words?** No. `Laws.rotation` is asked for all labels and all right angles. For the bare labels nothing is asked now; for the labels of the target the premise compares the forward field with one explicit polynomial and contains no turn of a word.
The choice `ref = 0` does not help: then the premise says that the fields of the target are zero in the limit, which `interaction` excludes.

**The reflection.** `BareArray` says how the adjoint `θ` acts. `mix` is not asked to commute with it, since no statement here uses this. The clause `reflection` of `RawArray.Laws` stays an input. Whoever proves it through the exact positivity of the auxiliary integral
(`PositiveFromTwo`) needs the additional property `BareReflected v v' → BareReflected (mix m n v) (mix m n v')`; the maps of the notes have it (Reflection §5).

**The list `BareInputs`** implies `OpenInputs`, and it is a change of form: no estimate disappears. The lattice fields are replaced by the numbers `mix` and `ref`, and `rotation` by `null`. One clause is new, `antisymmetric`: the rows of `Z` are antisymmetric in the indices of the field strength.
The clauses about `X` are asked for every array with `IsBare`; all these arrays have the same labels, fields and symmetries (`IsBare.group` excludes further symmetries, for which the clause `kernel` of `LimitData` would be false).
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

/-! ## Bare polynomials -/

/-- The infinite lattice. The gluino site `x` is the point `2x + 1` of the lattice of the links. -/
abbrev Point := Fin 4 → ℤ

/-- The links of the infinite lattice; `U (y,i)` belongs to the link from `y` to `y + e_i`. -/
abbrev Links := Point × Fin 4 → SU2

/-- The Grassmann algebra of the gluino components `(z, spin, colour)` on the infinite lattice. -/
abbrev Gluinos := ExteriorAlgebra ℂ (Point × Fin 4 × Fin 3 →₀ ℂ)

/-- One gluino component. -/
def bareGluino (q : Point × Fin 4 × Fin 3) : Gluinos := ExteriorAlgebra.ι ℂ (Finsupp.single q 1)

/-- The entries of the link matrices and the gluino components, as functions of the links. -/
def letters : Set (Links → Gluinos) :=
  Set.range (fun (e : (Point × Fin 4) × Fin 2 × Fin 2) (U : Links) => algebraMap ℂ Gluinos ((U e.1).val e.2.1 e.2.2)) ∪ Set.range fun q (_ : Links) => bareGluino q

/-- **The bare polynomials**: everything generated by the letters, with the constants. Gauge invariance is not asked; the labels of the notes are invariant. -/
def Bare : Subalgebra ℂ (Links → Gluinos) := Algebra.adjoin ℂ letters

/-! ## Reading at a site -/

/-- The sign of the gluino after `t` has been wrapped into the window `(-N/2, N/2]`: `-1` for an odd number of periods. -/
def seamSign (N : ℕ+) (t : ℤ) : ℂ := (-1) ^ ((t - (t : ZMod N.val).valMinAbs) / (N.val : ℤ)).natAbs

/-- The links as seen from the gluino site `x`. -/
def seenLinks {N : ℕ+} (x : Lattice N) (U : GaugeField (N*2)) : Links := fun e => U (fun μ => ((2 * (x μ).valMinAbs + e.1 μ : ℤ) : ZMod (N*2 : ℕ+).val), e.2)

/-- The gluino as seen from the site `x`, with the signs of the seams. -/
def seenGluinos {N : ℕ+} (x : Lattice N) : Gluinos →ₐ[ℂ] Grassmann N :=
  ExteriorAlgebra.map (Finsupp.linearCombination ℂ fun q : Point × Fin 4 × Fin 3 =>
    (∏ μ, seamSign N ((x μ).valMinAbs + q.1 μ)) • (Pi.single (fun μ => x μ + (q.1 μ : ZMod N.val), q.2.1, q.2.2) 1 : Component N → ℂ))

/-- **The field of a bare polynomial** at the site `x`. -/
def bareField {N : ℕ+} (x : Lattice N) (U : GaugeField (N*2)) (v : Bare) : Grassmann N := seenGluinos x (v.val (seenLinks x U))

/-! ## The right angles and the reflection on bare polynomials -/

/-- The signed permutation `M` on the lattice of the links, about the point `(1,1,1,1)`, which is the gluino site zero. -/
def aboutOne (M : Matrix (Fin 4) (Fin 4) ℤ) (y : Point) : Point := fun μ => 1 + (M *ᵥ fun ν => y ν - 1) μ

/-- `U'` are the links `U` pulled back by `M`: the link from `y` to `y + e_i` gets the matrix of the link between the images of these points, inverted if the image runs backwards. As `quarterLinks`. -/
def PulledBack (M : Matrix (Fin 4) (Fin 4) ℤ) (U U' : Links) : Prop :=
  ∀ y i l, (M l i = 1 → U' (y,i) = U (aboutOne M y, l)) ∧ (M l i = -1 → U' (y,i) = (U (aboutOne M (y + Pi.single i 1), l))⁻¹)

/-- The matrix by which a right angle acts on spinors; `quarterSpin` for a quarter turn (`QuarterLift`). -/
def liftSpin (A B : SL2) : Matrix (Fin 4) (Fin 4) ℂ := reindex finSumFinEquiv finSumFinEquiv (fromBlocks (A⁻¹).val 0 0 B.valᵀ)

/-- The turned gluino: the component at `z` goes to the site `M z`. -/
def turnGluinos (M : Matrix (Fin 4) (Fin 4) ℤ) (s : Matrix (Fin 4) (Fin 4) ℂ) : Gluinos →ₐ[ℂ] Gluinos :=
  ExteriorAlgebra.map (Finsupp.linearCombination ℂ fun q : Point × Fin 4 × Fin 3 => ∑ β, s q.2.1 β • Finsupp.single (M *ᵥ q.1, β, q.2.2) 1)

/-- **`v'` is the bare polynomial `v`, turned by `(A,B)`.** For a right angle there is exactly one `v'`. -/
def BareTurned (A B : SL2) (v v' : Bare) : Prop :=
  ∀ M : Matrix (Fin 4) (Fin 4) ℤ, Turns A B (M.map Int.cast) → ∀ U U', PulledBack M U U' → v'.val U = turnGluinos M (liftSpin A B) (v.val U')

/-- The sign change of the time. -/
def flipMatrix : Matrix (Fin 4) (Fin 4) ℤ := diagonal fun μ => if μ = 3 then -1 else 1

/-- The adjoint with the reflection of the time, on the gluino: antilinear, it reverses products, and it has the coefficients of `Paper.conjugation`. -/
structure IsAdjoint (τ : Gluinos →ₛₗ[starRingEnd ℂ] Gluinos) : Prop where
  one : τ 1 = 1
  mul : ∀ a b, τ (a * b) = τ b * τ a
  gluino : ∀ z α a, τ (bareGluino (z,α,a)) = ∑ β, (-(chargeConj * gamma 3) β α) • bareGluino (flipMatrix *ᵥ z, β, a)

/-- **`v'` is the adjoint of `v`, reflected in the time.** -/
def BareReflected (v v' : Bare) : Prop :=
  ∀ τ, IsAdjoint τ → ∀ U U', PulledBack flipMatrix U U' → v'.val U = τ (v.val U')

/-- The linear map `m` commutes with the right angle `(A,B)`. -/
def CommutesAt (A B : SL2) (m : Bare →ₗ[ℂ] Bare) : Prop := ∀ v v', BareTurned A B v v' → BareTurned A B (m v) (m v')

/-! ## The labels of the target -/

/-- A right angle on the labels of the target. The bilinears are fixed. -/
def labelTurn (A B : SL2) (M : Matrix (Fin 4) (Fin 4) ℤ) : (Field → ℂ) →ₗ[ℂ] (Field → ℂ) :=
  Fintype.linearCombination ℂ fun
    | .bilinear u => Pi.single (.bilinear u) 1
    | .strength ρ σ α => ∑ ρ', ∑ σ', ∑ β, ((M ρ' ρ * M σ' σ : ℤ) * liftSpin A B α β : ℂ) • Pi.single (.strength ρ' σ' β) 1

/-- The adjoint with the reflection of the time: `Paper.conjugation`, with a sign for each index `3`. -/
def labelAdjoint (u : Field → ℂ) : Field → ℂ :=
  ∑ l, conj (u l) • match l with
    | .bilinear r => Pi.single (.bilinear !r) 1
    | .strength ρ σ α => ∑ β, ((flipMatrix ρ ρ * flipMatrix σ σ : ℤ) * -(chargeConj * gamma 3) β α : ℂ) • Pi.single (.strength ρ σ β) 1

/-- **The two actions are those of `Paper.Target`**, if the time factors are taken into account. A test of the two definitions. -/
def LabelsAgree : Prop :=
  ∀ o' : Ops (Field → ℂ), ForTarget o' →
    (∀ (A B : SL2) (M : Matrix (Fin 4) (Fin 4) ℤ), RightAngle A B → Turns A B (M.map Int.cast) → ∀ u, timed LinearMap.id (labelTurn A B M u) = o'.rot (A,B) (timed LinearMap.id u)) ∧
    ∀ u, timed LinearMap.id (labelAdjoint u) = o'.star (timed LinearMap.id u)

/-! ## The array -/

variable {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Field Field ℂ}

/-- **`X` is the array of the bare polynomials with the numbers `mix`.** Its labels are the sums `b u + ι v`. -/
structure IsBare (X : RawArray p N Z) (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (ι : Bare →ₗ[ℂ] X.R) : Prop where
  labels : ∀ r, ∃ u v, r = X.b u + ι v
  /-- The sum is direct, and `b` vanishes exactly on what is symmetric in the indices of the field strength. -/
  direct : ∀ u v, X.b u + ι v = 0 ↔ ((∀ r, u (.bilinear r) = 0) ∧ ∀ ρ σ α, u (.strength ρ σ α) = u (.strength σ ρ α)) ∧ v = 0
  /-- The array has no symmetries but the right angles and the adjoint. -/
  group : ∀ g : X.E, ∃ A B, RightAngle A B ∧ (g = X.turn (A,B) ∨ g = X.θ * X.turn (A,B))
  field : ∀ m n v x U, X.Φ m n (ι v) x U = bareField x U (mix m n v)
  turn : ∀ A B, RightAngle A B → ∀ v v', BareTurned A B v v' → X.turn (A,B) • ι v = ι v'
  adjoint : ∀ v v', BareReflected v v' → X.θ • ι v = ι v'
  turn_target : ∀ A B M, RightAngle A B → Turns A B (M.map Int.cast) → ∀ u, X.turn (A,B) • X.b u = X.b (labelTurn A B M u)
  adjoint_target : ∀ u, X.θ • X.b u = X.b (labelAdjoint u)

/-- **Bare polynomials give an array**, for every number of sites. -/
def BareArray : Prop :=
  ∀ (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (Z : ℕ → ℕ → Matrix Field Field ℂ) (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare),
    (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) → (∀ m n ρ σ α k, Z m n (.strength ρ σ α) k = -Z m n (.strength σ ρ α) k) →
    (∀ m n, CommutesAt (-1) (-1) (mix m n)) → ∃ (X : RawArray p N Z) (ι : Bare →ₗ[ℂ] X.R), IsBare X mix ι

/-! ## Right angles -/

/-- The value of a word of bare polynomials on one lattice, with the numbers `m`; the formula of `RawArray.value`. An odd number of seams changes the sign of all gluinos. -/
def bareValue (d β : ℝ) (c : SU2 → ℝ) (N : ℕ+) (m : Bare →ₗ[ℂ] Bare) (w : Word Bare) : ℂ :=
  expectation β c fun U => (w.map fun e => ∑ x : Lattice N, ((d / N : ℝ) : ℂ)^4 •
    (wrapped d true e.2 (position (d / N) x) • bareField x U (m e.1) + wrapped d false e.2 (position (d / N) x) • gluinoParity (bareField x U (m e.1)))).prod

/-- **Bare polynomials turn exactly**, on each lattice. -/
def BareTurns : Prop :=
  ∀ (d β : ℝ) (c : SU2 → ℝ) (N : ℕ+) (m : Bare →ₗ[ℂ] Bare), 0 < d → IsCutoff c → (∀ A B, RightAngle A B → CommutesAt A B m) →
    ∀ A B, RightAngle A B → ∀ w w' : Word Bare, Separate d w →
      List.Forall₂ (fun e e' => BareTurned A B e.1 e'.1 ∧ ∀ x x' : Space, quaternion x' = A.val * quaternion x * B.valᵀ → e'.2 x' = e.2 x) w w' →
        bareValue d β c N m w' = bareValue d β c N m w

/-- The map `ref` from the labels of the target to bare polynomials commutes with the right angles. -/
def Equivariant (ref : (Field → ℂ) →ₗ[ℂ] Bare) : Prop :=
  ∀ A B M, RightAngle A B → Turns A B (M.map Int.cast) → ∀ u, BareTurned A B (ref u) (ref (labelTurn A B M u))

/-- **The comparison of whole words** with bare polynomials that turn exactly. The lattices `N'`, the couplings `β'` and the numbers `mix'` of the reference may be others than those of the array. All are chosen before the limits. *An estimate.* -/
def Reference (X : RawArray p N Z) (ι : Bare →ₗ[ℂ] X.R) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) : Prop :=
  ∃ (N' : ℕ → ℕ → ℕ+) (β' : ℕ → ℕ → ℝ) (mix' : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (ref : (Field → ℂ) →ₗ[ℂ] Bare),
    (∀ m n A B, RightAngle A B → CommutesAt A B (mix' m n)) ∧ Equivariant ref ∧
    ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S → ∀ m (w : Word ((Field → ℂ) × Bare)), Separate (p m) w →
      Tendsto (fun n => bareValue (p m) (β' m (φ n)) c (N' m (φ n)) (mix' m (φ n)) (w.map fun e => (ref e.1.1 + e.1.2, e.2))) atTop
        (𝓝 (S m (w.map fun e => (X.b e.1.1 + ι e.1.2, e.2))))

/-- **The difference of the target and the reference is null**, beside all words, in every limit of the cutoffs and at every period. *An estimate.* -/
def NullReference (X : RawArray p N Z) (ι : Bare →ₗ[ℂ] X.R) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (ref : (Field → ℂ) →ₗ[ℂ] Bare) : Prop :=
  ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S → ∀ m u, NullAt (p m) (S m) (X.b u - ι (ref u))

/-- **The clause `rotation` of `RawArray.Laws` from the comparison.** -/
def RotationFromReference : Prop :=
  ∀ (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ) (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (X : RawArray p N Z) (ι : Bare →ₗ[ℂ] X.R),
    IsCutoff c → (∀ m, 0 < p m) → IsBare X mix ι → Reference X ι c β → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S →
      ∀ m (A B : SL2), RightAngle A B → ∀ w w' : Word X.R, Separate (p m) w →
        List.Forall₂ (fun e e' => e'.1 = X.turn (A,B) • e.1 ∧ ∀ x x' : Space, quaternion x' = A.val * quaternion x * B.valᵀ → e'.2 x' = e.2 x) w w' → S m w' = S m w

/-- **The comparison from the labels of the target only**, on the same lattices. -/
def ReferenceFromNull : Prop :=
  ∀ (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ) (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (X : RawArray p N Z) (ι : Bare →ₗ[ℂ] X.R)
    (ref : (Field → ℂ) →ₗ[ℂ] Bare), IsCutoff c → (∀ m, 0 < p m) → IsBare X mix ι → (∀ m n A B, RightAngle A B → CommutesAt A B (mix m n)) → Equivariant ref → NullReference X ι c β ref → Reference X ι c β

/-! ## The list -/

/-- The clauses `reflection` and `many` of `RawArray.Laws`, unchanged. -/
structure RawArray.LawsButRotation (X : RawArray p N Z) (S : ℕ → Word X.R → ℂ) : Prop where
  reflection : ∀ m k (a : Fin k → ℂ) (w w' : Fin k → Word X.R),
    (∀ i, Separate (p m) (w i) ∧ ∀ e ∈ w i, ∀ x ∈ tsupport e.2, -(p m / 2) < x 3 ∧ x 3 < 0) →
    (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x)) (w i) (w' i).reverse) → ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ l, conj (a i) * a l * S m (w' i ++ w l) = r
  many : ∀ A : Finset X.R, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word X.R), 0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
    (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
      ‖S m w‖ ≤ Real.exp (C * p m ^ 4) * (w.map fun e => C / ε ^ K * (Finset.range (j+1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod

/-- **`OpenInputs` with numbers in place of the lattice fields.** The choices `mix`, `ref` replace `X`, and `null` replaces the clause `rotation`. By `BareArray` there is an array `X` as in the last four clauses, and `IsBare` determines its labels, fields and symmetries. -/
structure BareInputs where
  c : SU2 → ℝ
  p : ℕ → ℝ
  N : ℕ → ℕ → ℕ+
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ
  mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare
  ref : (Field → ℂ) →ₗ[ℂ] Bare
  cutoff : IsCutoff c
  period : ∀ m, 0 < p m
  periods : Tendsto p atTop atTop
  cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ
  sites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop
  coupling : ∀ m, Tendsto (β m) atTop atTop
  blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0
  antisymmetric : ∀ m n ρ σ α k, Z m n (.strength ρ σ α) k = -Z m n (.strength σ ρ α) k
  turns : ∀ m n A B, RightAngle A B → CommutesAt A B (mix m n)
  equivariant : Equivariant ref
  /-- The clause `bounded` of `LatticeLimit`. -/
  bounded : ∀ k l (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k → ∃ (B : ℝ) (s : Finset (ℕ × ℕ)),
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ f : 𝓢(Fin k → Space, ℂ), tsupport f ⊆ K →
      ‖latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l f‖ ≤ B * s.sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) f
  words : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → X.Bounded c β
  null : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → NullReference X ι c β ref
  /-- The clauses `reflection` and `many` of `RawArray.Laws`. -/
  laws : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S → X.LawsButRotation S
  rest : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W → Nonempty (LimitData X W)

def RootFromBare : Prop := Nonempty BareInputs → Paper.SuperYangMills

theorem rootFromBare_of (ha : BareArray) (hr : RotationFromReference) (hn : ReferenceFromNull) (h : RootFromOpen) : RootFromBare := by
  rintro ⟨I⟩
  have e : RightAngle (-1) (-1) := by
    have e : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
    exact ⟨e, e, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩
  obtain ⟨X, ι, hX⟩ := ha I.p I.N I.Z I.mix I.blocks I.antisymmetric fun m n => I.turns m n _ _ e
  exact h ⟨{ I with
    X := X
    words := I.words X ι hX
    laws := fun φ S hφ hS => ⟨hr _ _ _ _ _ _ X ι I.cutoff I.period hX (hn _ _ _ _ _ _ X ι I.ref I.cutoff I.period hX I.turns I.equivariant (I.null X ι hX)) φ S hφ hS,
      (I.laws X ι hX φ S hφ hS).reflection, (I.laws X ι hX φ S hφ hS).many⟩
    rest := I.rest X ι hX }⟩

end
end TargetReconstruction
