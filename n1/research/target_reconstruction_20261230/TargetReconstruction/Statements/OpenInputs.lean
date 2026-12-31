import TargetReconstruction.Statements.LimitsFromBounds
import TargetReconstruction.Statements.LowerInputs

/-!
# What is left for the target: one list of inputs

`OpenInputs` is the list of statements that are not proved in Lean and that together give `Paper.SuperYangMills` (`RootFromOpen`). It joins two earlier lists, `BoundInputs` (nothing is assumed to converge) and `LowerInputs` (the exact laws are asked beside finitely many labels). `rootFromOpen_of` derives `RootFromOpen` from seven closed statements that are
proved in other files: `TargetCutoffs`, `FirstFromCutoff`, `FieldsFromRaw`, `MomentumFromLower`, `NullFromLower`, `AlgebraFromLower`, `RootFromBounds`.

**It is conditional.** No clause below is proved in Lean for the lattice fields, and no step of the paper is finished by this list. The places in the notes are paper arguments, conditional on the packets that they cite.

## The clauses, in the order of the quantifiers

**1. Choices, before every limit.** The cutoff function, the periods `p m`, the numbers of sites `N m n`, the couplings `β m n`, the renormalizations `Z m n` and the lattice fields `X : RawArray p N Z` with raw labels. The clauses `cutoff`, `period`, `periods`, `cells`, `sites`, `coupling`, `blocks` and those of `RawArray` are choices or exact at
each cutoff (Steps 13 to 15). That one choice serves for everything below is itself a statement (Schedule symmetry, Proposition 1).

**2. About the finite lattices, with no limit.**

| clause | in words | kind | step |
|---|---|---|---|
| `words` | at a fixed period each word is bounded in the cutoff; the bound may depend on everything else | estimate | 14 |
| `bounded` | the correlations of the target at decreasing times: one bound with one order of the test functions for all long periods | estimate | 14–16 |

**3. About every limit `S` of the cutoffs** (`laws`, for each sequence of cutoffs along which all words converge at all periods).

| clause | in words | kind | step |
|---|---|---|---|
| `rotation` | right angles, with the raw labels turned | an error that has to vanish in the limit (one forward plaquette) | 17 |
| `reflection` | reflection positivity on the torus | comparison with an auxiliary integral | 5, 18 |
| `many` | many separated fields: one factor for the volume, one for each field | estimate; the constants may depend on `S` | 15, 20 |

**4. About every limit `W` of the periods** (`rest`, for each `S` as in 3. and each sequence of periods along which all words converge). The data of `LimitData` are chosen after `W`: the labels `V`, the space `M`, the variations `δ`, the numbers `z`, `y`, `w`, `n` and the fields `R`.

| clause | beside | in words | kind | step |
|---|---|---|---|---|
| `momentum` | words of `M` | the flux of `Θ` around a field gives its derivative | Ward | 17 |
| `laws.conserved` | words of `M` | the supercurrent is conserved | Ward | 26 (a) |
| `algebra` | words of `M` | `{δ, δ*}` is a derivative and `{δ, δ} = 0` | Ward | 23 (a), 27 (a), 30 (b) |
| `laws.upper`, `laws.lower` | words of `M` | the variations of the two bilinears | Ward | 29 |
| `variation.antisymmetric` | words of `M` | the antisymmetric part of the variation of the current is a curl | Ward | 23 (a), 26 (a) |
| `approximated` | all words | each field is approximated near its support by words of `M` | **estimate, the hard one of this part** | – |
| `flux.flux` | all words | the flux of the supercurrent around a field `v` is a field `δ v` | Ward | 27 (a) |
| `variation.spin` | all words | the flux of the angular current turns a field | Ward | 17, 27 (a) |
| `flux.vacuum` | – | the vacuum energy density is not positive | estimate | 30 (a) |
| `interaction` | – | at short distance the bilinear has a logarithm, and four fermions do not follow the pairing rule | estimate, **no complete proof on paper is known to us** | 22 |
| `laws.derivative` | all words | the derivative of a local field is a local field | exact, then the limit | 14–16 |
| `laws.w_ne` | – | one number is not zero | from the notes | 29 |
| `finite`, `onto`, `kernel`, `rot`, `star`, `label`, `faithful`, `limit`, `labels`, `variation.mean` | – | `V` are the raw labels modulo those that vanish in `W`, with the operations of the target; labels are centred | choice of labels; `kernel` and `faithful` are statements about `W` | 14, 17, 18, 20 |

## Why the clauses of 4. may be asked for every limit

* **`approximated`.** Schedule generation says after its Theorem 2: "The theorems hold for every choice of the sequences in the construction". So it holds for each `W`, with `M` = the classes of the fields of dimension at most `9/2`.
* **The laws beside words of `M`.** The notes prove them for an older functional and carry them over by Older fields, Theorem 2 (10). That theorem takes a *further* subsequence, and its maps can depend on it. This does no harm: `W` is a limit already, so it is the same along the further subsequence, and all clauses speak about `W` only. The data `δ`, `z`, `y`, `w`,
  `R`, `n` may depend on `W`, and `LimitData` allows this.
* **`flux.vacuum`.** The choices that give the value `e = 0` are made in 1. Along each subsequence the value is the same (Schedule symmetry §6, "The value of `e`").
* So nothing in 4. has to be asked for one distinguished limit. **No clause of this list is about one limit only.** The proof of the root uses one pair `S`, `W`; it cannot say in advance which one, since `LimitsFromBounds` gets it by compactness. This is the reason for "every".

## What is used of the clauses beside all words

For each `W` the composition first gets the correlations at the periods for labels in `V` (`FieldsFromRaw`) and the clauses `PeriodicLaws`. Then: the translation law for all labels (`MomentumFromLower`), the four null labels beside all words (`NullFromLower`), the algebra for all labels (`AlgebraFromLower`). The result is `BoundInputs`.

**No circle.** All clauses must be proved without the forward cone, rotations by other angles, `RightAngles`, smooth functions at points, and without convergence of the correlations. The clauses beside words of `M` must not be obtained from the same laws beside all words. A proof of `algebra` may use `flux.vacuum`; the proof of `flux.vacuum` may use (17) of the algebra
note, which is proved without `e = 0`, and must not use `algebra` with `e = 0`.

**Is it empty?** With `Z = 0` and vanishing target fields, `interaction` fails; it is the only clause that excludes this. For `M = ⊤` the clause `approximated` is trivial, but `finite` forbids it unless `V` is finite-dimensional.

**Sufficient conditions that are proved in Lean** (each has its own unproved hypotheses): `reflection` (`PositiveFromTwo`), `rotation` (`RotationFromDefect`), `laws.conserved` (`ConservedFromBreaking`), `flux.vacuum` (`EnergyInputs`), `interaction` and `bounded` (Guo, #2272, #2321). They are not used here, so that the list stays independent of the way in which a clause is proved.

This file has definitions only, except for the composition.
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

variable {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Field Field ℂ}

/-- **What is asked of one limit `W`**, after the subsequences. The clauses are those of `Continuum`; the exact laws are asked beside words with labels in a finite-dimensional space `M`, as in `LowerInputs`. -/
structure LimitData (X : RawArray p N Z) (W : Word X.R → ℂ) where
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
  /-- The labels in infinite volume are the raw labels modulo those that vanish in `W`. -/
  π : X.R →ₗ[ℂ] V
  onto : Function.Surjective π
  kernel : ∀ (g : X.E) r, π r = 0 → π (g • r) = 0
  rot : ∀ A B : SL2, RightAngle A B → ∀ r, π (X.turn (A,B) • r) = o.rot (A,B) (π r)
  star : ∀ r, π (X.θ • r) = o.star (π r)
  label : ∀ u, π (X.b u) = timed j u
  faithful : ∀ u, timed j u = 0 → X.b u = 0
  /-- The limit, for labels in `V`. -/
  W' : Word V → ℂ
  limit : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1, e.2)) = W w
  /-- On paper the labels of dimension at most `9/2`. -/
  M : Submodule ℂ V
  finite : FiniteDimensional ℂ M
  approximated : Approximated W' M
  /-- The exact laws beside words of `M`. -/
  momentum : MomentumOn W' M
  algebra : AlgebraOn W' M d δ (fun α => o.adjointVariation (δ α))
  variation : LowerVariation o W' M j d δ z y R n
  laws : LowerLaws W' M j d δ z y w
  labels : TargetLabels o o' j
  /-- Beside all words. -/
  flux : UpperFluxLaws o (pointsOf W') j δ z y
  interaction : ShortDistance o (pointsOf W') j
attribute [instance] LimitData.group LimitData.module

/-- **What is left.** The choices come first, then two bounds on the finite lattices, then the laws of every limit of the cutoffs, then `rest` for every limit of the periods. -/
structure OpenInputs where
  c : SU2 → ℝ
  p : ℕ → ℝ
  N : ℕ → ℕ → ℕ+
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ
  X : RawArray p N Z
  cutoff : IsCutoff c
  period : ∀ m, 0 < p m
  periods : Tendsto p atTop atTop
  cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ
  sites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop
  coupling : ∀ m, Tendsto (β m) atTop atTop
  blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0
  words : X.Bounded c β
  /-- The clause `bounded` of `LatticeLimit`. -/
  bounded : ∀ k l (K : Set (Fin k → Space)), IsCompact K → K ⊆ ordered k → ∃ (B : ℝ) (s : Finset (ℕ × ℕ)),
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ f : 𝓢(Fin k → Space, ℂ), tsupport f ⊆ K →
      ‖latticeCorrelation (N := N m n) (p m / N m n) (β m n) c (Z m n) l f‖ ≤ B * s.sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) f
  laws : ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S → X.Laws S
  rest : ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W → Nonempty (LimitData X W)

/-- **The root from what is left.** -/
def RootFromOpen : Prop := Nonempty OpenInputs → Paper.SuperYangMills

/-! ## The composition -/

private theorem half : RightAngle (-1) (-1) := by
  have e : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
  exact ⟨e, e, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩

/-- The thinned array, with the operations of one limit; as `Continuum.raw`. -/
def LimitData.raw {X : RawArray p N Z} {W : Word X.R → ℂ} (Y : LimitData X W) {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} (hψ : StrictMono ψ) (hS : X.CutoffLimit c β φ S) (h : X.Laws S) :
    RawFields Y.o (timed Y.j) c (fun m => p (ψ m)) (fun m n => N (ψ m) (φ n)) (fun m n => β (ψ m) (φ n)) (fun m n => Z (ψ m) (φ n)) where
  R := X.R
  E := X.E
  s := X.s
  semilinear := X.semilinear
  π := Y.π
  onto := Y.onto
  kernel := Y.kernel
  P := X.turn (-1,-1)
  par := Y.rot _ _ half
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

/-- `Continuum` for the same limit: the exact laws beside all words. -/
theorem OpenInputs.continuum (hc : TargetCutoffs) (hf : FirstFromCutoff) (f : FieldsFromRaw) (hm : MomentumFromLower) (hn : NullFromLower) (ha : AlgebraFromLower)
    (I : OpenInputs) {φ ψ : ℕ → ℕ} {S : ℕ → Word I.X.R → ℂ} {W : Word I.X.R → ℂ} (hφ : StrictMono φ) (hψ : StrictMono ψ) (hS : I.X.CutoffLimit I.c I.β φ S) (hW : PeriodLimit ψ S W)
    (Y : LimitData I.X W) : Nonempty (Continuum I.X W) := by
  have ss : ∀ v, Y.o.star (Y.o.star v) = v := fun v => by
    obtain ⟨q, rfl⟩ := Y.onto v
    rw [← Y.star, ← Y.star, smul_smul, I.X.θ_sq, one_smul]
  have sr : ∀ A B A' B' : SL2, RightAngle A B → IsConj B A' → IsConj A B' → ∀ v, Y.o.star (Y.o.rot (A,B) v) = Y.o.rot (A',B') (Y.o.star v) := fun A B A' B' h e e' v => by
    obtain ⟨q, rfl⟩ := Y.onto v
    rw [← Y.rot A B h, ← Y.star, ← Y.star, ← Y.rot A' B' (h.swap e e'), smul_smul, smul_smul, I.X.θ_turn A B A' B' h e e']
  obtain ⟨σ, -, F, C, -, -, -, hC, ht, hR, hw⟩ := f Y.V Y.o (timed Y.j) I.c _ _ _ _ ss sr (I.periods.comp hψ.tendsto_atTop)
    (I.cells.imp fun ℓ h => ⟨h.1, hψ.tendsto_atTop.eventually h.2⟩) (Y.raw hψ hS (I.laws φ S hφ hS))
  have P : PeriodicLaws Y.o (fun m => I.p (ψ m)) C := periodicLaws_of_parts
    (fun m => firstLaws_of_target hc hf Y.o (F m) (I.period (ψ m)) I.cutoff ((I.sites (ψ m)).comp hφ.tendsto_atTop) (hC m)) ht hR
  have hl := hw Y.W' fun w h => (Y.limit w h).symm ▸ hW w h
  have L : WordLaws Y.W' C := ⟨hl, hm Y.V Y.o Y.W' _ C P hl Y.M Y.momentum Y.approximated⟩
  have null (v : Y.V) (h : NullOn Y.W' Y.M v) : IsNull (pointsOf Y.W') v := (hn Y.V Y.o Y.W' _ C P L Y.M Y.approximated v h).2
  have con := fun α => null _ (Y.laws.conserved α)
  have h := ha Y.V Y.o Y.o' Y.j Y.W' _ C Y.d Y.δ Y.z Y.y P L Y.labels Y.laws.derivative con Y.flux.flux Y.M Y.algebra Y.approximated
  exact ⟨{ Y with
    momentum := L.momentum
    variation := ⟨fun μ ν => null _ (Y.variation.antisymmetric μ ν), Y.variation.spin, Y.variation.mean⟩
    laws := ⟨Y.laws.derivative, con, Y.laws.w_ne, fun α => null _ (Y.laws.upper α), fun α => null _ (Y.laws.lower α), h.algebra, h.algebra_zero⟩ }⟩

theorem rootFromOpen_of (hc : TargetCutoffs) (hf : FirstFromCutoff) (f : FieldsFromRaw) (hm : MomentumFromLower) (hn : NullFromLower) (ha : AlgebraFromLower) (r : RootFromBounds) : RootFromOpen :=
  fun ⟨I⟩ => r ⟨{ I with
    rest := fun φ ψ S W hφ hψ hS hW => (I.rest φ ψ S W hφ hψ hS hW).elim fun Y => I.continuum hc hf f hm hn ha hφ hψ hS hW Y }⟩

end
end TargetReconstruction
