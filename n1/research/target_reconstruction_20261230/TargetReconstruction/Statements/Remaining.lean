import TargetReconstruction.Statements.Auxiliary
import TargetReconstruction.Statements.BareLabels
import TargetReconstruction.Statements.EnergyOnLattice

/-!
# What is left for the target, in one list

`RootFromRemaining`: if `AuxiliaryPositive` holds and the data of `RemainingInputs` exist, then `Paper.SuperYangMills`. The list joins `OpenInputs`, `BareInputs` and `EnergyBoundInputs` and the reduction of the reflection positivity (`Compared`). It is composed from
closed theorems that are proved in other files: `BareArray`, `RotationFromReference`, `ReferenceFromNull`, `RootFromEnergyBounds`, and here `ReflectionFromComparison`.

**It is conditional, and no step of the paper is finished by it.** No clause marked "estimate", "exact, not proved" or "tie" below is proved in Lean for the lattice fields. Against the older lists it changes the form: three clauses about limits are replaced by the
statements from which the notes derive them. It is one list of inputs, not the only possible one.

**The names of the notes** are those of `OpenInputs`: "Schedule x" is `overlap_schedule_x_dec26.md`, "Older fields", "Algebra", "Higher action", "Cubic rotations", "Both deletions", "Vacuum energy" as there, in `n1/research/overlap_adjoint_20261205`; "packet n" is `n1/research/native_referee_source_packetn_20261231`.
The paper arguments are conditional on the estimates that they cite.

## What replaces what

| older clause | here |
|---|---|
| the lattice fields `X` (`OpenInputs`) | the numbers `mix`, `ref` |
| `laws.rotation` | `null` |
| `laws.reflection` | `comparison`, `even`, and the hypothesis `AuxiliaryPositive` of the root |
| `flux.vacuum` for every limit; couplings and periods given in advance | `estimates` for the two partition functions, `energy`, and the selection of `δ` and of the periods, which is a theorem |

**Not replaced: `laws.conserved`** (Step 26 (a)) by Step 25, that is by `CurrentRead` and `BreakingVanishes` of `ConservedFromBreaking`. Reasons:
1. The clause is asked beside words of the finite-dimensional `M` only. The two premises are asked beside all separated words, so the exchange would ask for more. A version beside words of `M` would be a new theorem.
2. The coefficients `z`, `y` and the labels `V` are chosen after the limit `W`; the breaking term lives on the finite lattices. The coefficients would have to be chosen before the limits, or along a further subsequence.
3. The two premises need smooth and nearly local lattice fields (`SmoothFields`, `NearFields`) for the labels of `V`, which `LimitData` does not contain.
4. On paper `BreakingVanishes` is equivalent to the conservation once the other two premises hold. The notes prove the conservation for an older functional and carry it over (Schedule symmetry, Lemma 1 (a)), not on the sequence of the target.

The reduction stays available in its file.

**The mass in `comparison`** is the additive mass of `auxOperator`, not the centered mass of the fit: a centered mass `m_c` belongs to `m_c/(1 - m_c)`, and `u = 2s` for the heat time `s`. The contact map between the two forms belongs into the fields `Y`
(see the header of `Statements/Auxiliary.lean`).

## The clauses, in the order of the quantifiers

**0. Beside the list.**

| statement | kind | step | source | a proof must not use |
|---|---|---|---|---|
| `AuxiliaryPositive`: the auxiliary integral is reflection positive on every even lattice | exact, closed, **proved** (`Auxiliary/Positive.lean`) | 5 | another route, in Fock space, is upstream's: `integral_reflected_split`, `midpoint_complex_psd` are in Lean; the assembly is a draft (packet 187) | – |

**1. Chosen first** (`P : Energy.Partitions`): the cutoff function, the periods, the numbers of sites, the bare coupling as a function of `δ`, the scalar factors `u`. Its clauses are choices or exact.

| clause | in words | kind | step | note | a proof must not use |
|---|---|---|---|---|---|
| `even` | the number of sites is even for all large cutoffs (**new condition**) | choice; `32` times a power of three in the notes | 5 | Vacuum energy §6 (b); Schedule limits §3; packet 213, §1 | – |
| `estimates.{R, lo, hi, C₁, space}` | the interval of `δ` is long enough | choice | 13 | Vacuum energy §5, (15), (16) | – |
| `estimates.{size, small}` | growth in the volume; a lower bound of `Z_P` for the smallest boxes | estimate | 14 | First boxes (1), Vacuum energy, Lemma 1 (b); Lemma 3 | the selection |
| `estimates.twist` | `Z_P ≤ Z_A` in the limit | estimate | 5, 14 | Vacuum energy, Lemma 2 | the selection |
| `estimates.scalar` | one lattice as two boxes: the scalar factors differ by at most `η V` | estimate | 14 | Division periods (2) | the selection |
| `estimates.{coupling, rate, shift, weak}` | the bare coupling as a function of `δ` | estimate on the trajectory | 13 | Occupied trajectory (4)–(6); Vacuum energy (15), (16) | the selection |
| `estimates.sign` | at bounded deficits the energy is not negative in the limit | estimate, uniform in the coupling and the cutoffs; the notes use the positivity of the limit | 30 (a) | Vacuum energy, Lemma 7, with Theorem 2 of the sign note | the selection, or that the energy is zero for all couplings |

**2. After the selection** (`arrays`): for all sequences `c`, `q`, for almost every `δ`, and for every subsequence `s` of the periods with bounded deficits, there are further subsequences `t` of the cutoffs and `v` of the periods along which the data of `RemainingArray` exist. So all clauses below are asked at periods with bounded deficits only (Schedule symmetry, Proposition 1), and only along `t`, `v`:
* `t`, one for all periods: the schedule of the notes is chosen along a subsequence of the cutoffs ("Induction selects one cutoff per plateau", Common schedule §1; one subsequence for all periods, Schedule limits §1). `Z`, `mix` and the estimates exist on the retained cutoffs only.
* `v`: the lower bound (3) of Common schedule §1 holds beyond an onset at each period. Before it the notes have no estimate, and `words`, `null`, `comparison` are asked at every period of the array.

| clause | in words | kind | step | note | a proof must not use |
|---|---|---|---|---|---|
| `Z`, `blocks`, `antisymmetric` | the renormalization of the target fields | choice | 13, 14 | Schedule limits §1 | – |
| `mix`, `turns` | the renormalization of all other local fields, a linear map that commutes with the right angles | choice | 14 | Schedule reflection §5 | – |
| `ref`, `equivariant` | the polynomial that turns exactly and stands for each target field (clover for forward plaquette) | choice | 17 | packet 211, forward face §§1–4 | – |
| `bounded` | the correlations of the target: one bound, with one order of the test functions, for all long periods | estimate | 14–16 | Schedule limits §§3, 4; packet 211, common selectand §4 | (A) |
| `words` | at a fixed period each word is bounded in the cutoff | estimate | 14 | Schedule limits §1, §4 (9); packet 211, common selectand §3 | (A) |
| `null` | the target field minus its polynomial vanishes in each limit, beside every word | estimate | 17 | packet 211, forward face §§3, 4 | (A), `rotation` |
| `comparison` (`close`) | the values of reflected words, on the target lattice and in the auxiliary integral, differ by at most `r t` for all large `t`, from a threshold on that may depend on the words; first the cutoff goes, then `t → ∞` | estimate: Steps 7–14 for both integrals | 5, 7–14 | Schedule reflection §1 (1); packets 175, 181, 213, positive/cells/periods §§2–4 | (A), any positivity of the limit |
| `many` | many separated fields: one factor for the volume, one for each field | estimate; the constants may depend on `S` | 15, 20 | Schedule operators, Proposition 1 (11); packet 201 | (A), a Hilbert space |
| `energy` | along a subsequence the energies converge to `ℓ`; if `ℓ ≤ 0`, the data of 3. exist | tie of the partition functions to the limit theory | 15, 30 (a) | Vacuum energy (13); Schedule symmetry §6 | the selection, or `e = 0` for all couplings; `ℓ ≤ 0` may be used |

(A): right angles of a limit, rotations by other angles, the forward cone, smooth functions at points, convergence of the correlations, or anything derived from them.

**3. For each limit** `S` of the cutoffs and `W` of the periods, inside `energy` (`LimitData X W`). All data are chosen after `W`. Everything here is as in `OpenInputs`, whose header gives the details, also the reasons why it may be asked for every limit.

| clause | beside | kind | step | note | a proof must not use |
|---|---|---|---|---|---|
| `momentum` | `M` | Ward | 17 | Older fields, Corollary 3 (a), (14) | (A), (M), the conserved supercurrent |
| `laws.conserved` | `M` | Ward | 26 (a) | Both deletions (7), carried over; Schedule symmetry, Lemma 1 (a) | (A), (M) |
| `algebra` | `M` | Ward | 23 (a), 27 (a), 30 (b) | Higher action, Theorem 3 (15), carried over; Schedule symmetry, Theorem 2 (c) | (A), (M); `flux.vacuum` is allowed |
| `laws.upper`, `laws.lower` | `M` | Ward | 29 | Algebra, Lemma 2 and §3, carried over | (A), (M) |
| `variation.antisymmetric` | `M` | Ward | 23 (a), 26 (a) | Algebra, Theorem 2 (17), carried over | (A), (M) |
| `approximated` | all words | **estimate, the hard one of this part** | – | Schedule generation, Theorem 2 (a) | (A) |
| `flux.flux` | all words | Ward | 27 (a) | Schedule symmetry, Theorem 1 (2) | (A) |
| `variation.spin` | all words | Ward | 17, 27 (a) | Algebra, Theorem 5; Schedule symmetry, Theorem 1 (2) | (A) |
| `flux.vacuum` | – | follows on paper from `ℓ ≤ 0` and the tie (13); no separate estimate | 30 (a) | Vacuum energy (13), Theorem 1 | `algebra` with `e = 0` |
| `interaction` | – | estimate; the target fields are fixed by `Z` before the limits, so the matrix that mixes the two bilinears is part of `Z` | 22 | packets 155–157 and 172 (paper, not checked by us line by line), conditional on the short-distance limit of the low fields (Short(5) there) and on the convergence of the mixing of the two bilinears | (A) |
| `laws.derivative` | all words | exact, then the limit | 14–16 | Schedule symmetry, Theorem 2, after (5) | (A) |
| `laws.w_ne` | – | Ward; on paper it follows from the others only through `interaction` | 29 | Algebra, Lemma 2 | (A) |
| `onto`, `star`, `label`, `finite`, `variation.mean` | – | choice | – | `V` = raw labels modulo those that vanish in `W` | – |
| `limit`, `kernel`, `faithful`, `rot`, `labels` | – | statements about `W` | 17, 18 | the second table of `OpenInputs` | (A); `rot` may use `e = 0` |

(M): the same law beside all words, which is derived from the one beside `M`.

## Three points for a proof of the clauses for the fields of the notes

These are arguments on paper; nothing here is in Lean.

* **One reference for `Z` and `mix`.** `null` compares the target labels, normalized by `Z`, with polynomials normalized by `mix`, and `ref` does not depend on the lattice. Packets 170 and 211 normalize the target labels by a reference matrix. `n1/research/one_renormalization_20261230` normalizes the fields of the weights 3 and 7/2 at a level of its own. A proof of `null` needs one common reference on these two weights, on every lattice. It can be chosen, since no field lies below them.
* **The order of the factors inside a field.** The estimates of the notes are for self-ordered fields, the fields here are polynomials. This needs no further estimate and no clause. The contraction of two gluinos at one site is the constant matrix `C`, so the ordering is one linear map on the polynomials, the same on every lattice, and it commutes with the right angles. It can be a factor of `mix`. **This is our own argument, it is in no note.**
* **The plane of the reflection.** The notes reflect at a plane `(k+1/2) a₀` (Schedule reflection §1), the words here at the time zero. `a₀` is an odd multiple of the spacing `a`, since every ratio is a power of three. So the plane lies half-way between two sites `a x`, at `(K+1/2) a` with `K` integral, and the translation by `(K+1) a` carries the plane of `mirrorGluinoSite`, `-a/2`, to it. It is an exact symmetry of both integrals, with the signs at the seam, and of the fields, because `mix` is the same at every site. What remains is the shift by `a` between `x ↦ -1-x` and `flip`, in the argument of the test functions; it tends to zero with `n` at fixed `t`. The notes take words after the plane, here they lie before it; the turn by `π` in a plane that contains the time axis exchanges the two sides. `close` has the same spin matrix in both terms, so it does not depend on its sign.

## What the changes do not do

* **`comparison`.** The clause asks that some auxiliary couplings, masses and fields `Y` exist. As a statement of existence it may be no weaker than `reflection`; its content is the comparison for the fields of the notes. It is stated on the finite lattices, along all cutoffs, and speaks of no limit;
  `ReflectionFromComparison` carries it to every limit. The array contains the reflection `θ` of the labels, so a proof needs that `mix` commutes with the reflection (`BareReflected`). The maps of the notes do (Schedule reflection §5). The clause is not in the list, because no theorem uses it apart from this proof.
* **`flux.vacuum`** is still a field of `LimitData`, but it is asked only if `ℓ ≤ 0`, where the selection has provided the sign.
* **No clause becomes empty.** The arrays `X` over which `words` to `energy` are quantified exist, by `BareArray`. The limits exist, by `LimitsFromBounds`. The premise `H ≤ B` of `arrays` holds for some subsequence and almost every `δ`, by the selection. `interaction` excludes vanishing target fields, and with them the choice `Z = 0`, `ref = 0`.
* **The lattice** is the one of `Paper.Target`, for the partition functions too. The notes have another one (see `EnergyOnLattice`), so each estimate is asked for the lattice of the target.

This file has definitions only, except for the composition at the end.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Set Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}

/-! ## The comparison with the auxiliary integral, for raw labels -/

/-- **The comparison of Step 5 at the period `p m`, for the labels of an array.** It is `Compared`, with `PastFields` and `0 ≤ u`, for `RawArray.value`; the auxiliary fields and numbers are part of the data. `t` is the depth of the comparison: at a fixed `t` the cutoff `n` is removed first. `close` is weaker than the clause of `Compared` in one point: the bound is asked for all large `t` only, and the threshold may depend on the words, as in the note.
The clause `close` is **the estimate**; `β'`, `u`, `M`, `Y` are choices. -/
structure RawArray.Comparison (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m : ℕ) where
  /-- The coupling, the length of the evolution and the mass of the auxiliary integral. -/
  β' : ℕ → ℕ → ℝ
  u : ℕ → ℕ → ℝ
  M : ℕ → ℕ → ℝ
  /-- The fields in the auxiliary integral. -/
  Y : ℕ → ∀ n, X.R → Test → GaugeField (N m n * 2) → Grassmann (N m n)
  nonneg : ∀ t, ∀ᶠ n in atTop, 0 ≤ u t n
  past : PastFields (p m) (N m) Y
  close : ∀ (k : ℕ) (w w' : Fin k → Word X.R), (∀ i, Separate (p m) (w i) ∧ InHalf (p m) (w i)) →
    (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x)) (w i) (w' i).reverse) →
      ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ t in atTop, ∀ᶠ n in atTop, ∀ θ : Grassmann (N m n) → Grassmann (N m n), IsMirror θ → ∀ i j,
        ‖X.value c β m n (w' i ++ w j) - auxExpectation (β' t n) c (u t n) (M t n) (fun U => θ (product (Y t n) (w i) (mirrorLinks U)) * product (Y t n) (w j) U)‖ ≤ r t

/-- **The clause `reflection` of `RawArray.Laws` from the comparison and the exact positivity**: `PositiveFromTwo` for raw labels, and for every limit of the cutoffs. Closed. -/
def ReflectionFromComparison : Prop :=
  AuxiliaryPositive → ∀ (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ) (X : RawArray p N Z) (m : ℕ),
    IsCutoff c → 0 < p m → (∀ᶠ n in atTop, Even (N m n).val) → X.Comparison c β m → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S →
      ∀ k (a : Fin k → ℂ) (w w' : Fin k → Word X.R), (∀ i, Separate (p m) (w i) ∧ ∀ e ∈ w i, ∀ x ∈ tsupport e.2, -(p m / 2) < x 3 ∧ x 3 < 0) →
        (∀ i, List.Forall₂ (fun e e' => e'.1 = X.θ • e.1 ∧ ∀ x, e'.2 (flip x) = conj (e.2 x)) (w i) (w' i).reverse) → ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ l, conj (a i) * a l * S m (w' i ++ w l) = r

/-! ## The list -/

/-- **What is left at the selected periods.** `BoundArray` with numbers in place of the lattice fields (as in `BareInputs`) and with the comparison of Step 5 in place of `reflection`. -/
structure RemainingArray (c : SU2 → ℝ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ) (e : ℕ → ℝ) where
  Z : ℕ → ℕ → Matrix Field Field ℂ
  mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare
  ref : (Field → ℂ) →ₗ[ℂ] Bare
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
  comparison : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ m, Nonempty (X.Comparison c β m)
  /-- The clause `many` of `RawArray.Laws`. -/
  many : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S →
    ∀ A : Finset X.R, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word X.R), 0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
      (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
        ‖S m w‖ ≤ Real.exp (C * p m ^ 4) * (w.map fun e => C / ε ^ K * (Finset.range (j+1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod
  /-- `ℓ` is, on paper, a positive multiple of the energy density of the limit `W`. -/
  energy : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W →
    ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧ (ℓ ≤ 0 → Nonempty (LimitData X W))

/-- **What is left for the target**, apart from `AuxiliaryPositive`. The quantifiers over the cutoffs `c`, the periods `q`, the parameter `δ` of the coupling the subsequence `s` with bounded deficits, and the further subsequences `t`, `v` are those of `EnergyBoundInputs`. -/
structure RemainingInputs where
  P : Energy.Partitions
  even : ∀ i, ∀ᶠ n in atTop, Even (P.n i n).val
  estimates : P.Estimates
  arrays : ∀ c q : ℕ → ℕ, StrictMono c → StrictMono q → ∀ᵐ δ : ℝ ∂volume.restrict P.model.window, ∀ s : ℕ → ℕ, StrictMono s → ∀ (H r e : ℕ → ℝ) (B : ℝ),
    (∀ m, P.model.At δ (q (s m)) c (H m) (r m) (e m)) → (∀ m, H m ≤ B) →
      ∃ t v : ℕ → ℕ, StrictMono t ∧ StrictMono v ∧
        Nonempty (RemainingArray P.c (fun m => P.p (q (s (v m)))) (fun m n => P.n (q (s (v m))) (c (t n))) (fun m n => (P.b (q (s (v m))) (c (t n)) δ).re) (fun m => e (v m)))

/-- **The root from what is left.** `AuxiliaryPositive` is a closed statement about finitely many integrals; it is proved in `Auxiliary/Positive.lean`. -/
def RootFromRemaining : Prop := AuxiliaryPositive → Nonempty RemainingInputs → Paper.SuperYangMills

/-! ## The composition -/

/-- The numbers and the comparison give the array of `EnergyBoundInputs`. -/
theorem RemainingArray.bound (ha : BareArray) (hr : RotationFromReference) (hn : ReferenceFromNull) (hc : ReflectionFromComparison) (pos : AuxiliaryPositive)
    {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ} (A : RemainingArray c p N β e) (cutoff : IsCutoff c) (period : ∀ m, 0 < p m)
    (even : ∀ m, ∀ᶠ n in atTop, Even (N m n).val) : Nonempty (BoundArray c p N β e) := by
  have h1 : RightAngle (-1) (-1) := by
    have h : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
    exact ⟨h, h, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩
  obtain ⟨X, ι, hX⟩ := ha p N A.Z A.mix A.blocks A.antisymmetric fun m n => A.turns m n _ _ h1
  exact ⟨{ Z := A.Z, blocks := A.blocks, bounded := A.bounded, X := X, words := A.words X ι hX, energy := A.energy X ι hX
           laws := fun φ S hφ hS =>
            ⟨hr _ _ _ _ _ _ X ι cutoff period hX (hn _ _ _ _ _ _ X ι A.ref cutoff period hX A.turns A.equivariant (A.null X ι hX)) φ S hφ hS,
             fun m => (A.comparison X ι hX m).elim fun C => hc pos _ _ _ _ _ X m cutoff (period m) (even m) C φ S hφ hS, A.many X ι hX φ S hφ hS⟩ }⟩

theorem rootFromRemaining_of (ha : BareArray) (hr : RotationFromReference) (hn : ReferenceFromNull) (hc : ReflectionFromComparison) (h : RootFromEnergyBounds) : RootFromRemaining := by
  rintro pos ⟨I⟩
  refine h ⟨{ P := I.P, estimates := I.estimates, arrays := fun c q hc' hq => ?_ }⟩
  filter_upwards [I.arrays c q hc' hq] with δ hδ s hs H r e B hA hB
  obtain ⟨t, v, ht, hv, ⟨A⟩⟩ := hδ s hs H r e B hA hB
  exact ⟨t, v, ht, hv, A.bound ha hr hn hc pos I.P.cutoff (fun m => I.P.period _) fun m => (hc'.comp ht).tendsto_atTop.eventually (I.even _)⟩

end
end TargetReconstruction
