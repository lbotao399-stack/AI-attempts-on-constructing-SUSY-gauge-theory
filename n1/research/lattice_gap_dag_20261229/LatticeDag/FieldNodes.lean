import GoT.Lib.Labels
import LatticeGap.Root
import LatticeGap.Checks.Dim
import LatticeGap.Checks.Tube
import LatticeDag.Recover
import LocalBounds.Cone

/-!
# The local fields of the limit theory

This file splits the nodes `Tie`, `NullFields`, `FieldOperators`, `GradedLocality`, `LorentzRestored` and
`FieldsInSectors`. All leaves speak about one `Programme` `P` and one `Euclid P`.

**Data.** `Euclid P` has, for each selection, the correlation functions `G` at points, and the adjoint, the
rotations and the derivatives of labels. The labels are those of `P.R`.

**Three kinds of leaves.**
* About the lattice limit `s.S`: `PointFunctions`, `Translations`, `Rotations`, `Derivatives`,
  `ReflectionPositivity`, `FieldEquations`, `Chessboard` (in `Chessboard.lean`), `ManyFieldsO` (in `Ordered/Large.lean`).
* Closed, from Euclidean functions to operators: `WordSpace`, `PoincareAction`, `RealTimeFields`,
  `CovariantCyclic`, `TubeContinuation`, `Swap`. There is no lattice in them. Together they give one theory
  (`built_of_leaves`).
* About the sectors: `SectorFreeLimit`.

`Chosen` is not a theorem. It says that `P.limit s` is the reconstructed theory. `P.limit` is data, so this is a
choice (`exists_chosen`).

OA is `n1/research/overlap_adjoint_20261205`. *Operators*, *Symmetry*, *Short distance*, *Field equations*, *Sectors*,
*Limits*, *Translations note*, *Reflection note*, *Generation*, *Forward cone* are its `overlap_schedule_*_dec26.md`.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap Module

open private compact_approx from LocalBounds.Cone

namespace LatticeDag
namespace FieldNodes

/-! ## Data -/

/-- Operations on labels. In the notes they act on labels modulo null fields. They lift to labels, because
representations of `SL2 × SL2` are completely reducible. The action on null labels is free except for the parity: `rot (-1, -1)` must be
`-1` on every odd label, also on a null one, and `1` on every even label. So a null odd label cannot get the trivial action. -/
structure Ops where
  star : Label →ₛₗ[starRingEnd ℂ] Label
  rot : SL2 × SL2 →* Module.End ℂ Label
  der : Fin 4 → Module.End ℂ Label
  star_dim : ∀ n, ∀ V ∈ Label.dim n, star V ∈ Label.dim n
  der_dim : ∀ μ n, ∀ V ∈ Label.dim n, der μ V ∈ Label.dim (n + 2)
  rot_dim : ∀ g n, ∀ V ∈ Label.dim n, rot g V ∈ Label.dim n
  rot_poly : ∀ (V : Label) (ℓ : Label →ₗ[ℂ] ℂ), ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ,
    ∀ A B : SL2, ℓ (rot (A, B) V) =
      p.eval fun i => if i.1 then A.1 i.2.1 i.2.2 else B.1 i.2.1 i.2.2

/-- Fermion parity. -/
def Ops.par (o : Ops) : Module.End ℂ Label := o.rot (-1, -1)

/-- Correlation functions at Euclidean points. Only pairwise different points matter. -/
abbrev Points := ∀ k : ℕ, (Fin k → E4) → MultilinearMap ℂ (fun _ : Fin k => Label) ℂ

/-- The labels that vanish beside all other fields at different points. -/
def null (G : Points) : Submodule ℂ Label where
  carrier := {V | ∀ k (i : Fin k) (V' : Fin k → Label) x, Function.Injective x →
    G k x (Function.update V' i V) = 0}
  zero_mem' k i V' x _ := (G k x).map_update_zero V' i
  add_mem' {a b} ha hb k i V' x hx := by rw [(G k x).map_update_add, ha k i V' x hx, hb k i V' x hx, add_zero]
  smul_mem' c a ha k i V' x hx := by rw [(G k x).map_update_smul, ha k i V' x hx, smul_zero]

/-- The Euclidean data of the lattice limits of one programme. -/
structure Euclid (P : Programme) where
  o : Selection P.R → Ops
  G : Selection P.R → Points

/-! ### Words -/

/-- A product of smeared fields. Euclidean time increases to the right. -/
abbrev Wd := List (Label × Test)

/-- The value of a word. -/
def val (S : Schwinger) (l : Wd) : ℂ := S l.length (fun j => (l.get j).1) fun j => (l.get j).2

/-- The unit vector of time. -/
def e0 : E4 := EuclideanSpace.single 0 1

/-- The reflection at time zero. -/
def flip (x : E4) : E4 := x - (2 * x 0) • e0

/-- Compact supports, one after the other in time. -/
def Ordered (l : Wd) : Prop :=
  (∀ p ∈ l, HasCompactSupport p.2) ∧
    l.Pairwise fun p q => ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, x 0 < y 0

/-- An ordered word at positive times. -/
def Positive (l : Wd) : Prop := Ordered l ∧ ∀ p ∈ l, ∀ x ∈ tsupport p.2, 0 < x 0

/-- `l'` is the reflected word: adjoint labels, complex conjugate functions, reversed order. -/
def Reflected (o : Ops) (l l' : Wd) : Prop :=
  List.Forall₂ (fun p q => q.1 = o.star p.1 ∧ ∀ x, q.2 (flip x) = conj (p.2 x)) l l'.reverse

/-- `l'` is the word `l` translated by `y`. -/
def Moved (y : E4) (l l' : Wd) : Prop :=
  List.Forall₂ (fun p q => q.1 = p.1 ∧ ∀ x, q.2 (x + y) = p.2 x) l l'

/-- `l'` is the word `l` turned by the Euclidean rotation `(A, B)`. -/
def Turned (o : Ops) (A B : SL2) (l l' : Wd) : Prop :=
  List.Forall₂ (fun p q => q.1 = o.rot (A, B) p.1 ∧
    ∀ x x', euc x' = A.1 * euc x * B.1ᵀ → q.2 x' = p.2 x) l l'

/-- `Σ c̄ᵢ dⱼ S(F'ᵢ Gⱼ)`. If `F'` are the reflected words this is an inner product. -/
def form (S : Schwinger) {n m : ℕ} (c : Fin n → ℂ) (d : Fin m → ℂ) (F' : Fin n → Wd) (G : Fin m → Wd) : ℂ :=
  ∑ i, ∑ j, conj (c i) * d j * val S (F' i ++ G j)

/-! ## The Euclidean clauses -/

/-- The limit functional has smooth functions as kernels, away from coinciding points. Neighbours can be exchanged with
the sign of the statistics. [Operators, Lemma 2 (b) with (24), (25)] -/
structure PointClauses (S : Schwinger) (G : Points) (o : Ops) : Prop where
  empty : ∀ V f, S 0 V f = 1
  smooth : ∀ k V, ContDiffOn ℝ ∞ (fun x => G k x V) {x | Function.Injective x}
  kernel : ∀ k V f, TimeOrdered f → S k V f = ∫ x : Fin k → E4, G k x V * ∏ j, f j (x j)
  even : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ V x, Function.Injective x → o.par (V i) = V i →
    G k (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) = G k x V
  odd : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ V x, Function.Injective x → o.par (V i) = -V i →
    o.par (V j) = -V j → G k (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) = -G k x V

/-- The functions do not change under a common translation. [Translations note (1)] -/
def TranslationClause (G : Points) : Prop :=
  ∀ k (y : E4) x V, Function.Injective x → G k (fun j => x j + y) V = G k x V

/-- The functions are covariant under `Spin(4)`. The last clause is the relation of the rotations with the adjoint. Without
it an inner symmetry could be hidden in `rot`, and the boosts would not be unitary.
[Symmetry, Theorem 2 (b); Symmetry §9; Operators §6 (a)] -/
structure RotationClauses (G : Points) (o : Ops) : Prop where
  covariant : ∀ k (A B : SL2), A.1 ∈ unitaryGroup (Fin 2) ℂ → B.1 ∈ unitaryGroup (Fin 2) ℂ →
    ∀ x x' : Fin k → E4, Function.Injective x → (∀ j, euc (x' j) = A.1 * euc (x j) * B.1ᵀ) →
    ∀ V, G k x' (fun j => o.rot (A, B) (V j)) = G k x V
  null_rot : ∀ g, ∀ V ∈ null G, o.rot g V ∈ null G
  star_rot : ∀ A B A' B' : SL2, A'.1 = B.1.map conj → B'.1 = A.1.map conj →
    ∀ V, o.star (o.rot (A, B) V) - o.rot (A', B') (o.star V) ∈ null G

/-- The derivative of a field is a field. [Field equations, Corollary 1] -/
def DerivativeClause (G : Points) (o : Ops) : Prop :=
  ∀ k (j : Fin k) V x μ, Function.Injective x →
    HasDerivAt (fun t : ℝ => G k (Function.update x j (x j + t • EuclideanSpace.single μ (1 : ℝ))) V)
      (G k x (Function.update V j (o.der μ (V j)))) 0

/-- Reflection positivity, reality, and a bound for large translations in time. `positive` is about a real part, so `real` and
`star_star` (the reflection squares to one) are needed to make the form Hermitian.
[Limits, Theorem in §1 and §5 (11); Translations note (10); Operators §1 for the map `θ` of labels] -/
structure ReflectionClauses (S : Schwinger) (G : Points) (o : Ops) : Prop where
  positive : ∀ n (c : Fin n → ℂ) (F F' : Fin n → Wd), (∀ i, Positive (F i)) →
    (∀ i, Reflected o (F i) (F' i)) → 0 ≤ (form S c c F' F).re
  real : ∀ l l', Ordered l → Reflected o l l' → val S l' = conj (val S l)
  bounded : ∀ F F' (Ft : ℝ → Wd), Positive F → Reflected o F F' → (∀ t ≥ 0, Moved (t • e0) F (Ft t)) →
    ∃ C : ℝ, ∀ t ≥ 0, ‖val S (F' ++ Ft t)‖ ≤ C
  null_star : ∀ V ∈ null G, o.star V ∈ null G
  star_star : ∀ V, o.star (o.star V) - V ∈ null G

/-- One field near time zero is one operator between states at the distance `ε` from it, and its norm grows at most like a
power of `1/ε`. The words `E` are the states `F` moved by `ε`, and reflected for the bra. [Operators, Theorem 1 (1)] -/
def OperatorBound (S : Schwinger) (o : Ops) : Prop :=
  ∀ V, ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ ε, 0 < ε → ε ≤ 1 → ∀ h : Test, HasCompactSupport h →
    (∀ x ∈ tsupport h, |x 0| ≤ ε / 2) →
    ∀ n m (c : Fin n → ℂ) (d : Fin m → ℂ) (F F' E : Fin n → Wd) (K K' E' : Fin m → Wd),
      (∀ i, Positive (F i) ∧ Reflected o (F i) (F' i) ∧ ∃ L, Moved (ε • e0) (F i) L ∧ Reflected o L (E i)) →
      (∀ j, Positive (K j) ∧ Reflected o (K j) (K' j) ∧ Moved (ε • e0) (K j) (E' j)) →
      ‖form S c d E fun j => (V, h) :: E' j‖ ≤ C / ε ^ N * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h *
        √(form S c c F' F).re * √(form S d d K' K).re

/-- All Euclidean clauses. -/
structure Axioms (S : Schwinger) (G : Points) (o : Ops) : Prop where
  points : PointClauses S G o
  trans : TranslationClause G
  rot : RotationClauses G o
  der : DerivativeClause G o
  refl : ReflectionClauses S G o
  bound : OperatorBound S o

/-! ## Leaves about the lattice limit -/

section lattice
variable (P : Programme) (E : Euclid P)

/-- **Leaf.** The limits have smooth kernels, and fields have Bose or Fermi statistics. The note assumes that the vacuum energy is zero.
It needs this for the Euclidean flux of the supercurrents: `Energy.Choice P.tr`, a condition on the couplings, and `Energy.BoxFlux P n`, which is
proved from the leaf `Energy.FluxFormula` (`Energy.boxFlux_of_formula`). Both are premises in `Root.lean`. The node `VacuumEnergyZero` is proved with this leaf, so it must not be used for it.
Source: Operators, Lemma 2 (b) (24), (25). Owner: nobody. Closest merged: `actualNativeRow_locality`; it has commutation of lattice fields,
not of the limits of renormalized fields. -/
def PointFunctions : Prop := ∀ s, PointClauses s.S (E.G s) (E.o s)

/-- **Leaf.** The limit is invariant under all translations, not only those of the lattice.
Source: Translations note, Theorem (1). Owner: nobody. Closest merged: `originalU06ActualTransport851`, lattice translations. -/
def Translations : Prop := ∀ s, TranslationClause (E.G s)

/-- **Leaf.** The limit is covariant under `Spin(4)`. The couplings of `P.tr` must be those with vacuum energy zero. As for
`PointFunctions`, use `Energy.Choice P.tr` and `Energy.BoxFlux P n` for this, not the node `VacuumEnergyZero`. A rotated field must again be a field of `P.R`, as in
`Derivatives`.
Source: Symmetry, Proposition 1, Theorem 1 (the action on the labels), Theorem 2 (b) (covariance; it needs zero vacuum energy) and §9 (`star`); Rotations note. Owner: nobody. Closest merged: `originalRNMultiplierRep851`; it takes the
representation as a hypothesis. -/
def Rotations : Prop := ∀ s, RotationClauses (E.G s) (E.o s)

/-- **Leaf.** A derivative of a renormalized field is a renormalized field. This needs that each lower field with a derivative
on the test function is one of the fields of `P.R`. So this is also a condition on the choice of `P.R`; `Names.lean` lists all of them. **This leaf is the one place
where `Final` uses that `P.R` has all fields.** The label of the derivative may depend on the selection. Field equations §5 says that "all fields" is not shown at the level `r_w` of the
notes. #1905 shows it for a map whose new labels of dimension `w` are normalized at an interior level `q_w` of large index, chosen before the selections and the same for all of them.
Source: Schedule derivatives (2), (8) with Schedule limits §1; for `all fields` #1905 `n1/research/one_renormalization_20261230`, Lemmas 1 and 2 (paper, not reviewed; its
induction is proved there in Lean). Owner: nobody. Closest merged: nothing found. -/
def Derivatives : Prop := ∀ s, DerivativeClause (E.G s) (E.o s)

/-- **Leaf.** Reflection positivity for the renormalized fields, with an adjoint on labels.
Source: Limits, Theorem in §1 and §5 (11); Translations note (10); Operators §1. Owner: upstream's U05 (`OriginalU05OSGramLimit851`).
Closest merged: that file; it treats words of link variables and gluinos, not the fields `P.R.field`. -/
def ReflectionPositivity : Prop := ∀ s, ReflectionClauses s.S (E.G s) (E.o s)

/-- `T q` is at most as large as canonical dimensions allow, up to powers `r q ^ (-ε)`: its part of dimension `k/2` has the size
`r q ^ (k/2 - 4)`. A field of dimension `k/2`, smeared with a fixed function scaled to `r q` without a Jacobian, has the size `r q ^ (4 - k/2)`,
so these factors make it of order 1. A field may mix with fields of lower dimension. `A q k V` need not be homogeneous.
Source: Symmetry note, Lemma 3 (a). Logarithms in place of `r q ^ (-ε)` are proved in no note (Expansion note, §8). -/
def CanonicalSize {n : ℕ} (r : ℕ → ℝ) (T : ℕ → Label.dim n →ₗ[ℂ] Label.dim n) : Prop :=
  ∃ A : ℕ → ℕ → Label.dim n →ₗ[ℂ] Label, (∀ q k V, A q k V ∈ Label.dim k) ∧
    (∀ q V, (T q V : Label) = ∑ k ∈ Finset.range (n + 1), ((r q ^ ((k : ℝ) / 2 - 4) : ℝ) : ℂ) • A q k V) ∧
    ∀ ε : ℝ, 0 < ε → ∀ k V (l : Label →ₗ[ℂ] ℂ), ∃ C : ℝ, ∀ q, ‖l (A q k V)‖ ≤ C * r q ^ (-ε)

/-- At short distance the two-point functions of suitable fields of `P.R` tend to those of the free theory, where
only the free field equations are zero. This is no leaf and no hypothesis of the final theorems; it is used on paper in the proof of `SectorFreeLimit`. `freeLimit_of_level` in `FreeLevel.lean` derives it from `FreeLimitLevel`, which has the form of the notes, and `Derivatives`. One may take `∫ g a = 0`, so that expectation values of single fields play no role. `r q` are the interior scales and `T q` is the normalization at that scale.
The leaf uses only the rank of the free two-point form, so it does not say that `Γ` is the form of the free theory. `CanonicalSize` says that the fields are
not smaller than in the free theory, up to `r q ^ (-ε)`. Without it any theory with few enough null fields would do (`Checks/Trivial`).
Source: Short distance, Theorem 1 (9); Symmetry, Lemma 3 (a), for `CanonicalSize`; Field equations, Lemma 1, for the last clause. `T q` may depend on the selection. As in `Derivatives` the fields of `P.R` must be all fields:
the field of the label `u` at the level `q` is the field of another label at the fixed level, which has lower components.
Owner: nobody. Closest merged: nothing found. -/
def FreeLimit : Prop :=
  ∀ (s : Selection P.R) (n : ℕ), ∃ (r : ℕ → ℝ) (T : ℕ → Label.dim n →ₗ[ℂ] Label.dim n) (m : ℕ) (g : Fin m → Test) (h h' : ℕ → Fin m → Test)
    (Γ : Label.dim n → Label.dim n → ℂ),
    (∀ q, 0 < r q) ∧ Tendsto r atTop (𝓝 0) ∧ CanonicalSize r T ∧
    (∀ a, HasCompactSupport (g a) ∧ ∀ x ∈ tsupport (g a), 0 < x 0) ∧
    (∀ q a x, h q a (r q • x) = g a x ∧ h' q a (flip (r q • x)) = conj (g a x)) ∧
    (∀ V W, Tendsto (fun q => ∑ a, s.S 2 ![(E.o s).star (T q W), (T q V : Label)] ![h' q a, h q a]) atTop (𝓝 (Γ W V))) ∧
    ∀ V, Γ V V = 0 → V.1 ∈ freeNull

/-- **Leaf.** Up to each dimension there are at least as many null fields as in the free theory: the field equations hold in the
limit. `NullFields` is the other inequality, and no node has this one.
It follows from `ShortDistanceFrame` and a count of free polynomials (`LatticeOpen.equations_of_frame`). A proof of `ShortDistanceFrame`, `RotationsOnLabels`, `Derivatives` or
`WordRotationO` must not use that theorem: the note proves the frame from the field equations.
Source: Field equations, Theorem 1. Owner: nobody. -/
def FieldEquations : Prop :=
  ∀ (s : Selection P.R) (n : ℕ), finrank ℂ ↥(freeNull ⊓ Label.dim n) ≤ finrank ℂ ↥(null (E.G s) ⊓ Label.dim n)

end lattice

/-! ## Closed leaves: from Euclidean functions to operators -/

/-- The Hilbert space of the classes of words at positive times. -/
structure Space (S : Schwinger) (o : Ops) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  cls : Wd → H
  inner_cls : ∀ F F' K, Positive F → Positive K → Reflected o F F' → ⟪cls F, cls K⟫_ℂ = val S (F' ++ K)
  dense : Dense (Submodule.span ℂ (cls '' {F | Positive F}) : Set H)

attribute [instance] Space.normed Space.inner Space.complete

/-- **Leaf.** The Hilbert space exists. Source: Operators §1; Generation §1. Owner: upstream's U05. Closest merged:
`originalU05OSCompletion851` completes any positive form; the form on words with real coefficients of `val S` is missing. Short. -/
def WordSpace : Prop := ∀ S G o, Axioms S G o → Nonempty (Space S o)

/-- `cosh (z/2) + sinh (z/2) σ_k`: a boost for real `z`, a rotation for imaginary `z`. -/
def boost (k : Fin 3) (z : ℂ) : M2 := Complex.cosh (z / 2) • 1 + Complex.sinh (z / 2) • pauli k.succ

/-- The representation is the one given by the words. Translations in space and rotations of space move the words.
Translations in time and boosts are continued from Euclidean motions. This determines `U`. -/
structure Acts {S : Schwinger} {o : Ops} (K : Space S o) (U : PoincareRep K.H) : Prop where
  space : ∀ (y : E4) F F', y 0 = 0 → Positive F → Moved y F F' → U.trans y (K.cls F) = K.cls F'
  time : ∀ F (Ft : ℝ → Wd), Positive F → (∀ t ≥ 0, Moved (t • e0) F (Ft t)) →
    ∃ u : ℂ → K.H, ContinuousOn u {z | 0 ≤ z.im} ∧ DifferentiableOn ℂ u {z | 0 < z.im} ∧
      (∀ t : ℝ, u t = U.trans (t • e0) (K.cls F)) ∧ ∀ t : ℝ, 0 ≤ t → u (t * I) = K.cls (Ft t)
  spin : ∀ (A A' : SL2) F F', A.1 ∈ unitaryGroup (Fin 2) ℂ → A'.1 = A.1.map conj → Positive F →
    Turned o A A' F F' → U.lor A (K.cls F) = K.cls F'
  boosts : ∀ (k : Fin 3) (A B B' : ℝ → SL2) F (Ft : ℝ → Wd), (∀ t : ℝ, (A t).1 = boost k t) →
    (∀ t : ℝ, (B t).1 = boost k (t * I) ∧ (B' t).1 = (B t).1ᵀ) → Positive F →
    (∀ t, Turned o (B t) (B' t) F (Ft t)) →
    ∃ δ > 0, ∃ u : ℂ → K.H, DifferentiableOn ℂ u {z | |z.im| < δ} ∧
      (∀ t : ℝ, u t = U.lor (A t) (K.cls F)) ∧ ∀ t : ℝ, |t| < δ → Positive (Ft t) ∧ u (t * I) = K.cls (Ft t)

/-- **Leaf.** The Poincaré group acts, the vacuum is invariant and the spectrum lies in the forward cone.
Source: Generation, Corollary 2; Forward cone, Theorem 2; Symmetry, Theorem 4 (b). Owner: upstream's U05 and U06. Closest merged: `originalU05ConeBandsAssemble851` and
`originalRNMultiplierRep851`; they take the cone bands and the multiplier as hypotheses, and have no Euclidean rotations. The notes get the cone
from the charges. From `Rotations` it also follows by the standard argument (Osterwalder and Schrader; Klein and Landau). -/
def PoincareAction : Prop :=
  ∀ S G o, Axioms S G o → ∀ K : Space S o, ∃ U : PoincareRep K.H, Acts K U ∧ U.SpectrumIn forwardCone ∧
    (∀ x, U.trans x (K.cls []) = K.cls []) ∧ ∀ A, U.lor A (K.cls []) = K.cls []

/-- `φ` are the real-time fields given by the words: the matrix element of a field at the time `z` is holomorphic near
the real axis, and at `z = iτ` it is the Euclidean function with the field inserted at `τ`. This fixes `φ` only on vectors of words and
for compact supports. Together with the bounds in `FieldLaws` it determines `φ`, so the leaves about `φ` assume both. -/
structure Quantized {S : Schwinger} {o : Ops} (K : Space S o) (U : PoincareRep K.H) (Ω : U.smooth)
    (φ : Label →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ U.smooth) : Prop where
  vacuum : (Ω : K.H) = K.cls []
  smooth : ∀ F, Positive F → K.cls F ∈ U.smooth
  matrix : ∀ F F' L V, Positive F → Positive L → Reflected o F F' → ∃ δ > 0, ∃ w : ℂ → (Fin 3 → ℝ) → ℂ,
    ContinuousOn (fun p : ℂ × (Fin 3 → ℝ) => w p.1 p.2) {p | |p.1.im| < δ} ∧
    (∀ y, DifferentiableOn ℂ (fun z => w z y) {z | |z.im| < δ}) ∧
    (∀ h : Test, HasCompactSupport h → ∀ v : U.smooth, (v : K.H) = K.cls L →
      ⟪K.cls F, (φ V h v : K.H)⟫_ℂ = ∫ x : E4, h x * w (x 0) fun j => x j.succ) ∧
    ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| < δ) →
      val S (F' ++ (V, h) :: L) = ∫ x : E4, h x * w (x 0 * I) fun j => x j.succ

/-- The reconstructed theory with all labels, before null labels are divided out. The charges and the current multiplet are
not part of this file and are set to zero. -/
@[reducible] def raw {S : Schwinger} {o : Ops} (K : Space S o) (U : PoincareRep K.H) (Ω : U.smooth)
    (φ : Label →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ U.smooth) : Theory where
  H := K.H
  U := U
  Ω := Ω
  L := Label
  dim := Label.dim
  field := φ
  der := o.der
  star := o.star
  rot := o.rot
  δ := 0
  δb := 0
  Q := 0
  Qb := 0
  a := 0
  r := 0
  rb := 0
  φ := 0
  φb := 0
  R := 0
  J := 0
  Jb := 0
  Θ := 0

/-- The clauses of `Fields` about single fields. -/
structure FieldLaws (T : Theory) : Prop where
  field_bound : ∀ V, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v,
    ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(T.U.energy (k + N) v : T.H)‖
  field_star : ∀ V (h h' : Test), (∀ x, h' x = conj (h x)) → ∀ v w : T.U.smooth,
    ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ = ⟪(T.field (T.star V) h' w : T.H), (v : T.H)⟫_ℂ
  field_der : ∀ V μ (h h' : Test),
    (∀ x, h' x = fderiv ℝ h x (EuclideanSpace.single μ 1)) →
    T.field (T.der μ V) h = (if μ = 0 then -I else -1) • T.field V h'
  field_trans : ∀ V y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : T.U.smooth,
    T.U.trans y (T.field V h v) =
      (T.field V h' ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H)

/-- **Leaf.** The fields are operators at real time with energy bounds, and null labels have the field zero.
Source: Operators, Theorems 1 and 2 (1)-(5). Owner: nobody for these fields. Closest merged: `originalU06ActualSmear_adjoint851`, the adjoint of smears of one
bounded observable. -/
def RealTimeFields : Prop :=
  ∀ S G o, Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U →
    ∃ Ω φ, Quantized K U Ω φ ∧ FieldLaws (raw K U Ω φ) ∧ ∀ V ∈ null G, φ V = 0

/-- **Leaf.** The Lorentz group moves the fields, and local fields create a dense set in the norm. `LocalCore.cyclic` of upstream gives density for
all powers of the energy.
Source: Operators, Theorem 3 (a) (6) and (c). Owner: nobody. Closest merged: `originalRNMultiplierRep851`, no fields. -/
def CovariantCyclic : Prop :=
  ∀ S G o, Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Acts K U → Quantized K U Ω φ →
    FieldLaws (raw K U Ω φ) →
    (∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj → (∀ x, h' (lorentz A x) = h x) → ∀ v : U.smooth,
      U.lor A (φ V h v) = (φ (o.rot (A, A') V) h' ⟨U.lor A v, PoincareRep.lor_mem v.2 A⟩ : K.H)) ∧
    LocalCore.Total U (raw K U Ω φ).localVectors

/-- **Leaf.** Vacuum expectation values continue to the tube, with the Euclidean functions at Euclidean points.
Source: Operators §6 (26) and Theorem 3 (c). Owner: nobody. Closest merged: `LatticeGap.continues_unique` (ours), uniqueness only. -/
def TubeContinuation : Prop :=
  ∀ S G o, Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Acts K U → Quantized K U Ω φ →
    FieldLaws (raw K U Ω φ) →
    ∃ W : ∀ k : ℕ, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → ℂ,
      (∀ k V, Continues (raw K U Ω φ) V (W k V)) ∧
      ∀ k V (x : Fin k → E4), (∀ i j, i < j → x i 0 < x j 0) → W k V (euclid x) = G k x V

/-- **Leaf.** Two neighbours at spacelike distance can be exchanged in vacuum expectation values. This is the argument of Bargmann, Hall
and Wightman with the points of Jost. The two functions need not have compact support, by the energy bounds.
Source: Operators, Theorem 3 (b) with the set (27). Owner: nobody. Closest merged: `actualRNGraphLaw_local`; it assumes commutation of the
bounded operators before the limit. -/
def Swap : Prop :=
  ∀ S G o, Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Acts K U → Quantized K U Ω φ →
    FieldLaws (raw K U Ω φ) →
    ∀ (l l' : Wd) (p q : Label × Test), (∀ x ∈ l, HasCompactSupport x.2) → (∀ x ∈ l', HasCompactSupport x.2) →
      Spacelike p.2 q.2 →
      (o.par p.1 = p.1 → vev (raw K U Ω φ) (l ++ p :: q :: l') = vev (raw K U Ω φ) (l ++ q :: p :: l')) ∧
      (o.par p.1 = -p.1 → o.par q.1 = -q.1 →
        vev (raw K U Ω φ) (l ++ p :: q :: l') = -vev (raw K U Ω φ) (l ++ q :: p :: l'))

/-! ## The limit theory -/

/-- `M` is the theory reconstructed from `S`. -/
structure Built (S : Schwinger) (G : Points) (o : Ops) (M : Mixture) : Prop where
  euclidean : ∀ k (V : Fin k → Label) (f : Fin k → Test), TimeOrdered f →
    S k V f = ∫ x : Fin k → E4, M.W k V (euclid x) * ∏ j, f j (x j)
  value : ∀ k (V : Fin k → Label) (x : Fin k → E4), (∀ i j, i < j → x i 0 < x j 0) → M.W k V (euclid x) = G k x V
  continues : ∀ k (V : Fin k → Label), Continues M.T (fun j => M.read (V j)) (M.W k V)
  onto : Function.Surjective M.read
  dim : ∀ n, M.T.dim n = (Label.dim n).map M.read
  ker : LinearMap.ker M.read = null G
  star : ∀ V, M.T.star (M.read V) = M.read (o.star V)
  rot : ∀ g V, M.T.rot g (M.read V) = M.read (o.rot g V)
  der : ∀ μ V, M.T.der μ (M.read V) = M.read (o.der μ V)
  spaces : LabelSpaces M.T
  rotations : LabelRotations M.T
  fields : Fields M.T
  relativity : Relativity M.T
  locality : Locality M.T

/-- **Choice, not a theorem.** If a reconstructed theory exists, `P.limit s` is one. Other files need the same `P.limit` for the
charges and the current multiplet, about which `Built` says nothing. -/
def Chosen (P : Programme) (E : Euclid P) : Prop :=
  ∀ s, (∃ M, Built s.S (E.G s) (E.o s) M) → Built s.S (E.G s) (E.o s) (P.limit s)

/-! ## Leaf about the sectors -/

/-- **Leaf.** In almost every sector the vectors of suitable fields at short distance have the Gram matrix of the free theory.
Here `T q` is the normalization at the scale `r q`, and the test functions have integral zero. As in `FreeLimit` only the rank of `Γ` is used, and
`CanonicalSize` says that the fields of the sector are not smaller than free ones, up to `r q ^ (-ε)`. The note has the same `T q` in all sectors.
Source: Sectors, proof of Theorem 5 in §6: the mean by Short distance, Theorem 1, and the variance (14) by the same theorem for four fields; `CanonicalSize` as in `FreeLimit`. A Euclidean function at
positive times gives the same vector as a Schwartz function at real time, because the energy is positive.
Two remarks are ours. The note has no condition `∫ g = 0`. It can be added, since a field whose derivatives vanish on the free
vacuum is null. And the note uses its own decomposition; for any `D` with `Decomposes D` the variance is bounded in the
same way by the mean ergodic theorem in the sectors, which have one vacuum.
Owner: upstream, `overlap_adjoint_20261205/SelectedSector` (Issue 305, comment 8200807858); do not start this without them. Closest merged:
`SelectedSectors.lean` in `mass_gap_h1_native_point_transfer_20261228`, no statement that fields are not zero. -/
def SectorFreeLimit (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ D : Decomposition (P.limit s).T, Decomposes D → ∀ᵐ a ∂D.μ, ∀ n,
    ∃ (r : ℕ → ℝ) (T : ℕ → Label.dim n →ₗ[ℂ] Label.dim n) (m : ℕ) (g : Fin m → Test) (h : ℕ → Fin m → Test)
      (Γ : Label.dim n → Label.dim n → ℂ),
      (∀ q, 0 < r q) ∧ Tendsto r atTop (𝓝 0) ∧ CanonicalSize r T ∧ (∀ q b x, h q b (r q • x) = g b x) ∧ (∀ q b, ∫ x, h q b x = 0) ∧
      (∀ V W, Tendsto (fun q => ∑ b, ⟪((D.F a).field ((P.limit s).read (T q W)) (h q b) (D.F a).Ω : (D.F a).H),
        ((D.F a).field ((P.limit s).read (T q V)) (h q b) (D.F a).Ω : (D.F a).H)⟫_ℂ) atTop (𝓝 (Γ W V))) ∧
      ∀ V, Γ V V = 0 → V.1 ∈ freeNull

/-! ## Glue 1: ranks -/

/-- If the maps `ℓ q` vanish on the preimages of `K` and tend to maps with common kernel in `N`, then `K` is at most as large
as `N`. The normalizations `T q` need not be invertible. -/
theorem rank_le {D : Type*} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] {J : Type*} (K N : Submodule ℂ D)
    (T : ℕ → D →ₗ[ℂ] D) (l : ℕ → J → D →ₗ[ℂ] ℂ) (l0 : J → D → ℂ)
    (h0 : ∀ q i V, T q V ∈ K → l q i V = 0) (hl : ∀ i V, Tendsto (fun q => l q i V) atTop (𝓝 (l0 i V)))
    (hN : ∀ V, (∀ i, l0 i V = 0) → V ∈ N) : finrank ℂ K ≤ finrank ℂ N := by
  have a (q) : finrank ℂ K ≤ finrank ℂ (K.comap (T q)) := by
    have e : LinearMap.ker (K.mkQ ∘ₗ T q) = K.comap (T q) := by rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    have h1 := (K.mkQ ∘ₗ T q).finrank_range_add_finrank_ker
    have h2 := Submodule.finrank_le (LinearMap.range (K.mkQ ∘ₗ T q))
    have h3 := K.finrank_quotient_add_finrank
    rw [e] at h1
    omega
  obtain ⟨C, hC⟩ := N.exists_isCompl
  let b := finBasis ℂ C
  let v (c : Fin (finrank ℂ C) → ℂ) : D := ∑ j, c j • (b j : D)
  have vC (c) : v c ∈ C := C.sum_mem fun j _ => C.smul_mem _ (b j).2
  have v0 (c) (h : v c = 0) : c = 0 := by
    have : ∑ j, c j • b j = 0 := Subtype.ext (by simpa [v] using h)
    exact funext fun j => Fintype.linearIndependent_iff.mp b.linearIndependent c this j
  have good : ∃ q, K.comap (T q) ⊓ C = ⊥ := by
    by_contra! bad
    have (q) : ∃ c, ‖c‖ = 1 ∧ T q (v c) ∈ K := by
      obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).mp (bad q)
      let c := b.repr ⟨x, hx.2⟩
      have e : v c = x := by
        have := congrArg Subtype.val (b.sum_repr ⟨x, hx.2⟩)
        simpa [v, c] using this
      have c0 : (c : Fin _ → ℂ) ≠ 0 := fun h => x0 (by rw [← e]; simp [v, h])
      refine ⟨((‖(c : Fin _ → ℂ)‖⁻¹ : ℝ) : ℂ) • (c : Fin _ → ℂ), ?_, ?_⟩
      · rw [norm_smul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr c0)]
      · have : v (((‖(c : Fin _ → ℂ)‖⁻¹ : ℝ) : ℂ) • (c : Fin _ → ℂ)) = ((‖(c : Fin _ → ℂ)‖⁻¹ : ℝ) : ℂ) • x := by
          rw [← e]; simp only [v, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
        rw [this, map_smul]
        exact K.smul_mem _ hx.1
    choose c c1 cK using this
    obtain ⟨c', hc', φ, hφ, lim⟩ := (isCompact_sphere (0 : Fin (finrank ℂ C) → ℂ) 1).tendsto_subseq
      (x := c) fun q => by simpa using c1 q
    have : v c' ∈ N := hN _ fun i => by
      have e (q) (x) : l q i (v x) = ∑ j, x j * l q i (b j) := by simp [v]
      have t1 : Tendsto (fun q => l (φ q) i (v (c (φ q)))) atTop (𝓝 (∑ j, c' j * l0 i (b j))) := by
        simp only [e]
        exact tendsto_finset_sum _ fun j _ =>
          ((tendsto_pi_nhds.mp lim j)).mul ((hl i (b j)).comp hφ.tendsto_atTop)
      have t2 : Tendsto (fun q => l q i (v c')) atTop (𝓝 (∑ j, c' j * l0 i (b j))) := by
        simp only [e]
        exact tendsto_finset_sum _ fun j _ => (hl i (b j)).const_mul _
      rw [tendsto_nhds_unique (hl i (v c')) t2]
      refine tendsto_nhds_unique t1 ?_
      simp only [h0 _ i _ (cK _), tendsto_const_nhds]
    have z : v c' = 0 := (Submodule.disjoint_def.mp hC.disjoint) _ this (vC c')
    rw [v0 _ z] at hc'
    simp at hc'
  obtain ⟨q, hq⟩ := good
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_iff.mpr hq)
  have h2 := Submodule.finrank_add_eq_of_isCompl hC
  have h3 := a q
  omega

theorem finrank_comap_subtype (N D : Submodule ℂ Label) : finrank ℂ (N.comap D.subtype) = finrank ℂ ↥(N ⊓ D) := by
  rw [← Submodule.finrank_map_subtype_eq D (N.comap D.subtype), Submodule.map_comap_subtype, inf_comm]

/-- `rank_le` for labels up to one dimension. -/
theorem rank_dim {n : ℕ} {J : Type*} (K N : Submodule ℂ Label)
    (T : ℕ → Label.dim n →ₗ[ℂ] Label.dim n) (l : ℕ → J → Label.dim n →ₗ[ℂ] ℂ) (l0 : J → Label.dim n → ℂ)
    (h0 : ∀ q i V, (T q V : Label) ∈ K → l q i V = 0) (hl : ∀ i V, Tendsto (fun q => l q i V) atTop (𝓝 (l0 i V)))
    (hN : ∀ V, (∀ i, l0 i V = 0) → V.1 ∈ N) : finrank ℂ ↥(K ⊓ Label.dim n) ≤ finrank ℂ ↥(N ⊓ Label.dim n) := by
  rw [← finrank_comap_subtype, ← finrank_comap_subtype]
  exact rank_le _ _ T l l0 h0 hl hN

/-! ### Kernels -/

section kernel
set_option linter.unnecessarySeqFocus false
variable {S : Schwinger} {G : Points} {o : Ops} (h : PointClauses S G o)
include h

theorem kernel_integrable {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) :
    Integrable fun x : Fin k → E4 => G k x V * ∏ j, f j (x j) := by
  let A : Set (Fin k → E4) := Set.pi Set.univ fun j => tsupport (f j)
  have cA : IsCompact A := isCompact_univ_pi fun j => (hf.1 j).isCompact
  have iA : A ⊆ {x | Function.Injective x} := by
    intro x hx i j e
    by_contra n
    rcases lt_or_gt_of_ne n with l | l
    · have := hf.2 _ _ l _ (hx i trivial) _ (hx j trivial); rw [e] at this; exact lt_irrefl _ this
    · have := hf.2 _ _ l _ (hx j trivial) _ (hx i trivial); rw [e] at this; exact lt_irrefl _ this
  refine (integrableOn_iff_integrable_of_support_subset (s := A) fun x hx j _ => ?_).mp ?_
  · refine subset_tsupport _ fun h' => hx ?_
    change G k x V * ∏ j, f j (x j) = 0
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h', mul_zero]
  · refine ContinuousOn.integrableOn_compact cA ?_
    exact ((h.smooth k V).continuousOn.mono iA).mul (Continuous.continuousOn (by fun_prop))

omit h in
theorem pair_ordered {f g : Test} (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (l : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, x 0 < y 0) : TimeOrdered ![f, g] := by
  refine ⟨fun j => by fin_cases j <;> simpa, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simpa using l

/-- The two-point function as a linear map of the second label. -/
def pairing (W : Label) {f g : Test} (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (l : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, x 0 < y 0) : Label →ₗ[ℂ] ℂ where
  toFun V := S 2 ![W, V] ![f, g]
  map_add' V V' := by
    have hf := pair_ordered cf cg l
    simp only [h.kernel 2 _ _ hf]
    rw [← integral_add (kernel_integrable h _ hf) (kernel_integrable h _ hf)]
    congr 1; funext x
    have := (G 2 x).map_update_add ![W, 0] 1 V V'
    simp only [show ∀ a : Label, Function.update ![W, 0] 1 a = ![W, a] from fun a => by
      funext j; fin_cases j <;> simp] at this
    rw [this, add_mul]
  map_smul' c V := by
    have hf := pair_ordered cf cg l
    simp only [h.kernel 2 _ _ hf, RingHom.id_apply]
    rw [smul_eq_mul, ← integral_const_mul]
    congr 1; funext x
    have := (G 2 x).map_update_smul ![W, 0] 1 c V
    simp only [show ∀ a : Label, Function.update ![W, 0] 1 a = ![W, a] from fun a => by
      funext j; fin_cases j <;> simp] at this
    rw [this, smul_eq_mul, mul_assoc]

theorem pairing_null (W : Label) {V : Label} (hV : V ∈ null G) {f g : Test} (cf : HasCompactSupport f)
    (cg : HasCompactSupport g) (l : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, x 0 < y 0) : S 2 ![W, V] ![f, g] = 0 := by
  have hf := pair_ordered cf cg l
  rw [h.kernel 2 _ _ hf]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases i : Function.Injective x
  · have := hV 2 1 ![W, 0] x i
    simp only [show Function.update ![W, 0] 1 V = ![W, V] from by funext j; fin_cases j <;> simp] at this
    simp only [this, zero_mul, Pi.zero_apply]
  · suffices ∏ j, ![f, g] j (x j) = 0 by simp only [this, mul_zero, Pi.zero_apply]
    by_contra ne
    refine i fun a b e => ?_
    have s (j) : x j ∈ tsupport (![f, g] j) := subset_tsupport _ (Finset.prod_ne_zero_iff.mp ne j (Finset.mem_univ j))
    have := hf.2 0 1 (by decide) _ (s 0) _ (s 1)
    fin_cases a <;> fin_cases b <;> first | rfl | (simp only [Fin.zero_eta, Fin.mk_one] at e; rw [e] at this; exact absurd this (lt_irrefl _))

end kernel

theorem flip_zero (x : E4) : flip x 0 = -x 0 := by simp [flip, e0]; ring
theorem flip_flip (x : E4) : flip (flip x) = x := by
  ext μ
  by_cases h : μ = 0 <;> simp [flip, e0, h] <;> ring
theorem flip_continuous : Continuous flip := by unfold flip; fun_prop

theorem tsupport_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : Y → ℂ) {u : X → Y}
    (hu : Continuous u) : tsupport (f ∘ u) ⊆ u ⁻¹' tsupport f :=
  closure_minimal (fun _ hx => subset_tsupport f hx) ((isClosed_tsupport f).preimage hu)

/-- The support of a scaled function. -/
theorem scaled_support {h g : Test} {r : ℝ} (hr : 0 < r) (e : ∀ x, h (r • x) = g x) :
    ∀ x ∈ tsupport h, r⁻¹ • x ∈ tsupport g := by
  have : (h : E4 → ℂ) = g ∘ fun x => r⁻¹ • x := by
    funext x; have := e (r⁻¹ • x); rw [smul_inv_smul₀ hr.ne'] at this; exact this
  intro x hx
  rw [this] at hx
  exact tsupport_preimage g (continuous_const_smul r⁻¹) hx

theorem scaled_compact {h g : Test} {r : ℝ} (hr : 0 < r) (e : ∀ x, h (r • x) = g x) (c : HasCompactSupport g) :
    HasCompactSupport h := by
  have : (h : E4 → ℂ) = g ∘ fun x => r⁻¹ • x := by
    funext x; have := e (r⁻¹ • x); rw [smul_inv_smul₀ hr.ne'] at this; exact this
  rw [this]; exact c.comp_smul (inv_ne_zero hr.ne')

theorem null_bound {P : Programme} {E : Euclid P} (pt : PointFunctions P E) (fr : FreeLimit P E) (s : Selection P.R)
    (n : ℕ) : finrank ℂ ↥(null (E.G s) ⊓ Label.dim n) ≤ finrank ℂ ↥(freeNull ⊓ Label.dim n) := by
  obtain ⟨r, T, m, g, h, h', Γ, r0, -, -, hg, hh, lim, ker⟩ := fr s n
  have c (q a) := scaled_compact (r0 q) (fun x => (hh q a x).1) (hg a).1
  have p (q a) : ∀ x ∈ tsupport (h q a), 0 < x 0 := fun x hx => by
    have := (hg a).2 _ (scaled_support (r0 q) (fun x => (hh q a x).1) x hx)
    simpa [r0 q] using this
  have e (q a) : (h' q a : E4 → ℂ) = (conj ∘ h q a) ∘ flip := by
    funext x
    have h1 := (hh q a ((r q)⁻¹ • flip x)).2
    have h2 := (hh q a ((r q)⁻¹ • flip x)).1
    rw [smul_inv_smul₀ (r0 q).ne'] at h1 h2
    rw [flip_flip] at h1
    simp only [Function.comp, h1, h2]
  have c0 (q a) : HasCompactSupport (conj ∘ h q a) := (c q a).comp_left (map_zero _)
  have p' (q a) : ∀ x ∈ tsupport (h' q a), x 0 < 0 := fun x hx => by
    rw [e] at hx
    have h1 := tsupport_preimage (conj ∘ h q a) flip_continuous hx
    have := p q a _ (closure_mono (Function.support_comp_subset (map_zero _) _) h1)
    rw [flip_zero] at this; linarith
  have c' (q a) : HasCompactSupport (h' q a) := by
    rw [e]
    exact (c0 q a).comp_homeomorph ⟨⟨flip, flip, flip_flip, flip_flip⟩, flip_continuous, flip_continuous⟩
  have l (q a) : ∀ x ∈ tsupport (h' q a), ∀ y ∈ tsupport (h q a), x 0 < y 0 :=
    fun x hx y hy => (p' q a x hx).trans (p q a y hy)
  refine rank_dim (J := Label.dim n) _ _ T (fun q W => ∑ a, (pairing (pt s) ((E.o s).star (T q W)) (c' q a) (c q a) (l q a)) ∘ₗ
    (Label.dim n).subtype ∘ₗ T q) Γ ?_ (fun W V => ?_) fun V hV => ker V (hV V)
  · intro q W V hV
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    exact Finset.sum_eq_zero fun a _ => pairing_null (pt s) _ hV (c' q a) (c q a) (l q a)
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    exact lim V W

/-! ## Glue 2: locality of operators from vacuum expectation values -/

section locality
variable {T : Theory}

/-- The product of the fields of a word. -/
def wop (T : Theory) (l : List (T.L × Test)) : Module.End ℂ T.U.smooth := (l.map fun p => T.field p.1 p.2).prod

theorem wop_append (l l' : List (T.L × Test)) : wop T (l ++ l') = wop T l * wop T l' := by simp [wop]
theorem wop_cons (p : T.L × Test) (l) : wop T (p :: l) = T.field p.1 p.2 * wop T l := by simp [wop]

/-- Complex conjugation of test functions. -/
def cj (f : Test) : Test := SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) f

theorem cj_apply (f : Test) (x) : cj f x = conj (f x) := rfl

theorem field_left (h : Fields T) (V) (f : Test) (v w : T.U.smooth) :
    ⟪(T.field V f v : T.H), (w : T.H)⟫_ℂ = ⟪(v : T.H), (T.field (T.star V) (cj f) w : T.H)⟫_ℂ := by
  rw [← inner_conj_symm, h.field_star V f (cj f) (cj_apply f), inner_conj_symm]

/-- A word of the bra is a word of the ket. -/
theorem word_left (h : Fields T) (l : List (T.L × Test)) (hl : ∀ p ∈ l, HasCompactSupport p.2) :
    ∃ l' : List (T.L × Test), (∀ p ∈ l', HasCompactSupport p.2) ∧
      ∀ v w : T.U.smooth, ⟪(wop T l v : T.H), (w : T.H)⟫_ℂ = ⟪(v : T.H), (wop T l' w : T.H)⟫_ℂ := by
  induction l with
  | nil => exact ⟨[], by simp, fun v w => by simp [wop]⟩
  | cons p l ih =>
    obtain ⟨l', c, e⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    refine ⟨l' ++ [(T.star p.1, cj p.2)], ?_, fun v w => ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact c q hq
      · rw [List.mem_singleton.mp hq]
        exact (hl p List.mem_cons_self).comp_left (g := conj) (map_zero _)
    · rw [wop_cons, wop_append, Module.End.mul_apply, Module.End.mul_apply, field_left h, e]
      simp [wop]

/-- The energy bound of one field with the loss `N`. -/
def Loss (T : Theory) (V : T.L) (N : ℕ) : Prop :=
  ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v, ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤
    C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(T.U.energy (k + N) v : T.H)‖

theorem two_bound {V W : T.L} {N M : ℕ} (hN : Loss T V N) (hM : Loss T W M) (f g : Test) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v,
    ‖(T.field V f (T.field W g v) : T.H)‖ ≤ C * ‖(T.U.energy (N + M) v : T.H)‖ := by
  obtain ⟨C, s, h1⟩ := hN 0
  obtain ⟨C', s', h2⟩ := hM (0 + N)
  refine ⟨|C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f| * |C' * s'.sup (schwartzSeminormFamily ℂ E4 ℂ) g|,
    by positivity, fun v => ?_⟩
  have a := h1 f (T.field W g v)
  have b := h2 g v
  simp only [PoincareRep.energy, pow_zero, Module.End.one_apply] at a
  rw [zero_add] at a b
  calc _ ≤ _ := a
    _ ≤ |C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f| * ‖(T.U.energy N (T.field W g v) : T.H)‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ ≤ |C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f| *
        (|C' * s'.sup (schwartzSeminormFamily ℂ E4 ℂ) g| * ‖(T.U.energy (N + M) v : T.H)‖) :=
      mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) (abs_nonneg _)
    _ = _ := by ring

/-- If two fields can be exchanged in all vacuum expectation values, the operators can be exchanged. -/
theorem swap_ops (h : Fields T) (σ : ℂ) (p q : T.L × Test)
    (sw : ∀ l l' : List (T.L × Test), (∀ x ∈ l, HasCompactSupport x.2) → (∀ x ∈ l', HasCompactSupport x.2) →
      vev T (l ++ p :: q :: l') = σ * vev T (l ++ q :: p :: l')) :
    T.field p.1 p.2 * T.field q.1 q.2 = σ • (T.field q.1 q.2 * T.field p.1 p.2) := by
  rw [← sub_eq_zero]
  set X := T.field p.1 p.2 * T.field q.1 q.2 - σ • (T.field q.1 q.2 * T.field p.1 p.2) with hX
  have dense (x : T.U.smooth) (hx : ∀ w ∈ T.localVectors, ⟪(w : T.H), (x : T.H)⟫_ℂ = 0) : x = 0 := by
    by_contra n
    have n0 : 0 < ‖(x : T.H)‖ := norm_pos_iff.mpr fun e => n (Subtype.ext e)
    obtain ⟨w, hw, b⟩ := h.cyclic x 0 _ n0
    simp only [PoincareRep.energy, pow_zero, Module.End.one_apply] at b
    have e : ⟪((x - w : T.U.smooth) : T.H), (x : T.H)⟫_ℂ = ⟪(x : T.H), (x : T.H)⟫_ℂ := by
      rw [Submodule.coe_sub, inner_sub_left, hx w hw, sub_zero]
    have := norm_inner_le_norm (𝕜 := ℂ) ((x - w : T.U.smooth) : T.H) (x : T.H)
    rw [e, inner_self_eq_norm_sq_to_K] at this
    simp only [norm_pow, RCLike.norm_ofReal, abs_norm] at this
    nlinarith
  have words (l l' : List (T.L × Test)) (hl : ∀ x ∈ l, HasCompactSupport x.2) (hl' : ∀ x ∈ l', HasCompactSupport x.2) :
      ⟪(wop T l T.Ω : T.H), (X (wop T l' T.Ω) : T.H)⟫_ℂ = 0 := by
    obtain ⟨m, hm, e⟩ := word_left h l hl
    have := sw m l' hm hl'
    simp only [vev] at this
    change ⟪(T.Ω : T.H), (wop T _ T.Ω : T.H)⟫_ℂ = σ * ⟪(T.Ω : T.H), (wop T _ T.Ω : T.H)⟫_ℂ at this
    simp only [wop_append, wop_cons, Module.End.mul_apply] at this
    rw [e, hX]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sub, map_smul,
      Submodule.coe_sub, Submodule.coe_smul, inner_sub_right, inner_smul_right, this, sub_self]
  have loc (v) (hv : v ∈ T.localVectors) : X v = 0 := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l', hl', rfl⟩ := hv
      refine dense _ fun w hw => ?_
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨l, hl, rfl⟩ := hw; exact words l l' hl hl'
      | zero => simp
      | add x y _ _ hx hy => rw [Submodule.coe_add, inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [Submodule.coe_smul, inner_smul_left, hx, mul_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  obtain ⟨N, hN⟩ := h.field_bound p.1
  obtain ⟨M, hM⟩ := h.field_bound q.1
  obtain ⟨C, C0, b⟩ := two_bound (V := p.1) (W := q.1) hN hM p.2 q.2
  obtain ⟨C', C0', b'⟩ := two_bound (V := q.1) (W := p.1) hM hN q.2 p.2
  have bd (v) : ‖(X v : T.H)‖ ≤ (C + ‖σ‖ * C') * ‖(T.U.energy (N + M) v : T.H)‖ := by
    have b2 := b' v
    rw [add_comm M N] at b2
    rw [hX, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_sub, Submodule.coe_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, add_mul, mul_assoc]
    exact add_le_add (b v) (mul_le_mul_of_nonneg_left b2 (norm_nonneg _))
  refine LinearMap.ext fun v => ?_
  by_contra n
  have n0 : 0 < ‖(X v : T.H)‖ := norm_pos_iff.mpr fun e => n (Subtype.ext e)
  have A0 : 0 ≤ C + ‖σ‖ * C' := by positivity
  obtain ⟨w, hw, small⟩ := h.cyclic v (N + M) (‖(X v : T.H)‖ / (C + ‖σ‖ * C' + 1)) (by positivity)
  have e : X (v - w) = X v := by rw [map_sub, loc w hw, sub_zero]
  have := bd (v - w)
  rw [e] at this
  rw [lt_div_iff₀ (by positivity)] at small
  nlinarith [norm_nonneg (T.U.energy (N + M) (v - w) : T.H)]
end locality

/-! ## Glue 3: division by null labels -/

section quotient
variable (T : Theory) (N : Submodule ℂ T.L)

/-- The labels that may be divided out: invariant under all operations, with the field zero. -/
structure Trivial : Prop where
  star : ∀ V ∈ N, T.star V ∈ N
  rot : ∀ g, ∀ V ∈ N, T.rot g V ∈ N
  der : ∀ μ, ∀ V ∈ N, T.der μ V ∈ N
  field : ∀ V ∈ N, T.field V = 0

variable {T N}

/-- The field of a class of labels. -/
def qfield (h : Trivial T N) : (T.L ⧸ N) →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ T.U.smooth where
  toFun x := Quotient.liftOn' x (fun V => T.field V) fun V W e => by
    have := h.field _ ((Submodule.quotientRel_def N).mp e)
    rwa [map_sub, sub_eq_zero] at this
  map_add' x y := by
    obtain ⟨V, rfl⟩ := N.mkQ_surjective x
    obtain ⟨W, rfl⟩ := N.mkQ_surjective y
    exact map_add T.field V W
  map_smul' c x := by
    obtain ⟨V, rfl⟩ := N.mkQ_surjective x
    exact map_smul T.field c V

/-- The theory with the labels `T.L ⧸ N`. The charges and the multiplet are set to zero. -/
@[reducible] def quot (h : Trivial T N) : Theory where
  H := T.H
  U := T.U
  Ω := T.Ω
  L := T.L ⧸ N
  dim n := (T.dim n).map N.mkQ
  field := qfield h
  der μ := N.mapQ N (T.der μ) (h.der μ)
  star := N.liftQ (N.mkQ.comp T.star) fun V hV => (Submodule.Quotient.mk_eq_zero N).mpr (h.star V hV)
  rot :=
    { toFun := fun g => N.mapQ N (T.rot g) (h.rot g)
      map_one' := by
        refine LinearMap.ext fun x => ?_
        obtain ⟨V, rfl⟩ := N.mkQ_surjective x
        simp
      map_mul' := fun a b => by
        refine LinearMap.ext fun x => ?_
        obtain ⟨V, rfl⟩ := N.mkQ_surjective x
        simp }
  δ := 0
  δb := 0
  Q := 0
  Qb := 0
  a := 0
  r := 0
  rb := 0
  φ := 0
  φb := 0
  R := 0
  J := 0
  Jb := 0
  Θ := 0

variable (h : Trivial T N)
include h

theorem quot_local : (quot h).localVectors = T.localVectors := by
  unfold localVectors
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l.map fun p => ((N.mkQ_surjective p.1).choose, p.2), ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hl q hq
    · rw [List.map_map]
      congr 2
      refine List.map_congr_left fun p _ => ?_
      have := (N.mkQ_surjective p.1).choose_spec
      conv_lhs => rw [← this]
      rfl
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l.map fun p => (N.mkQ p.1, p.2), ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hl q hq
    · rw [List.map_map]
      rfl

theorem quot_fields (f : Fields T) : Fields (quot h) where
  vacuum_norm := f.vacuum_norm
  vacuum_trans := f.vacuum_trans
  field_bound x := by obtain ⟨V, rfl⟩ := N.mkQ_surjective x; exact f.field_bound V
  field_star x := by obtain ⟨V, rfl⟩ := N.mkQ_surjective x; exact f.field_star V
  field_der x := by obtain ⟨V, rfl⟩ := N.mkQ_surjective x; exact f.field_der V
  field_trans x := by obtain ⟨V, rfl⟩ := N.mkQ_surjective x; exact f.field_trans V
  cyclic v k s hs := by rw [quot_local h]; exact f.cyclic v k s hs

theorem quot_relativity (f : Relativity T) : Relativity (quot h) where
  spectrum := f.spectrum
  vacuum_lor := f.vacuum_lor
  field_lor x := by obtain ⟨V, rfl⟩ := N.mkQ_surjective x; exact f.field_lor V

theorem quot_spaces (f : LabelSpaces T) : LabelSpaces (quot h) where
  dim_mono _ _ l := Submodule.map_mono (f.dim_mono l)
  dim_finite n := by haveI := f.dim_finite n; exact inferInstanceAs (FiniteDimensional ℂ ↥((T.dim n).map N.mkQ))
  dim_top x := by
    obtain ⟨V, rfl⟩ := N.mkQ_surjective x
    obtain ⟨n, hn⟩ := f.dim_top V
    exact ⟨n, Submodule.mem_map_of_mem hn⟩
  der_dim μ n := by rintro _ ⟨V, hV, rfl⟩; exact ⟨_, f.der_dim μ n V hV, rfl⟩
  star_dim n := by rintro _ ⟨V, hV, rfl⟩; exact ⟨_, f.star_dim n V hV, rfl⟩

theorem quot_rotations (f : LabelRotations T) : LabelRotations (quot h) where
  rot_dim g n := by rintro _ ⟨V, hV, rfl⟩; exact ⟨_, f.rot_dim g n V hV, rfl⟩
  rot_poly x l := by
    obtain ⟨V, rfl⟩ := N.mkQ_surjective x
    exact f.rot_poly V (l ∘ₗ N.mkQ)

/-- A label that is even up to null labels has the same field as an even label. -/
theorem quot_locality (f : Locality T) : Locality (quot h) := by
  have pp (V) : T.par (T.par V) = V := by
    rw [Theory.par, ← Module.End.mul_apply, ← map_mul]
    have : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by ext <;> simp
    rw [this]; simp
  have even (V) (e : (quot h).par (N.mkQ V) = N.mkQ V) : ∃ V', T.par V' = V' ∧ N.mkQ V' = N.mkQ V := by
    refine ⟨(1 / 2 : ℂ) • (V + T.par V), by rw [map_smul, map_add, pp, add_comm], ?_⟩
    have e' : N.mkQ (T.par V) = N.mkQ V := e
    rw [map_smul, map_add, e', ← two_smul ℂ, smul_smul]; norm_num
  have odd (V) (e : (quot h).par (N.mkQ V) = -N.mkQ V) : ∃ V', T.par V' = -V' ∧ N.mkQ V' = N.mkQ V := by
    refine ⟨(1 / 2 : ℂ) • (V - T.par V), by rw [map_smul, map_sub, pp, ← smul_neg, neg_sub], ?_⟩
    have e' : N.mkQ (T.par V) = -N.mkQ V := e
    rw [map_smul, map_sub, e', sub_neg_eq_add, ← two_smul ℂ, smul_smul]; norm_num
  constructor
  · intro x y e
    obtain ⟨V, rfl⟩ := N.mkQ_surjective x
    obtain ⟨W, rfl⟩ := N.mkQ_surjective y
    obtain ⟨V', p, q⟩ := even V e
    rw [← q]
    exact f.local_even V' W p
  · intro x y e e'
    obtain ⟨V, rfl⟩ := N.mkQ_surjective x
    obtain ⟨W, rfl⟩ := N.mkQ_surjective y
    obtain ⟨V', p, q⟩ := odd V e
    obtain ⟨W', p', q'⟩ := odd W e'
    rw [← q, ← q']
    exact f.local_odd V' W' p p'

end quotient

/-! ## Glue 4: the reconstructed theory -/

/-- The derivative of a null label is null. -/
theorem null_der {G : Points} {o : Ops} (h : DerivativeClause G o) (μ) : ∀ V ∈ null G, o.der μ V ∈ null G := by
  intro V hV k i V' x hx
  have d := h k i (Function.update V' i V) x μ hx
  rw [Function.update_self, Function.update_idem] at d
  have op : IsOpen {x : Fin k → E4 | Function.Injective x} := by
    have : {x : Fin k → E4 | Function.Injective x} = ⋂ i, ⋂ j, {x | i ≠ j → x i ≠ x j} := by
      ext x; simp [Function.Injective, not_imp_not]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases e : i = j
    · simp [e]
    · simpa [e] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  have z : (fun t : ℝ => G k (Function.update x i (x i + t • EuclideanSpace.single μ (1 : ℝ)))
      (Function.update V' i V)) =ᶠ[𝓝 0] fun _ => 0 := by
    have c : Continuous fun t : ℝ => Function.update x i (x i + t • EuclideanSpace.single μ (1 : ℝ)) :=
      continuous_const.update i (by fun_prop)
    have : ∀ᶠ t : ℝ in 𝓝 0, Function.update x i (x i + t • EuclideanSpace.single μ (1 : ℝ)) ∈
        {x : Fin k → E4 | Function.Injective x} := c.continuousAt.eventually (op.mem_nhds (by simpa using hx))
    exact this.mono fun t ht => hV k i V' _ ht
  exact d.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq z)

/-- The closed leaves give a theory from the Euclidean functions. -/
theorem built_of_leaves (h1 : WordSpace) (h2 : PoincareAction) (h3 : RealTimeFields) (h4 : CovariantCyclic)
    (h5 : TubeContinuation) (h6 : Swap) {S : Schwinger} {G : Points} {o : Ops} (h : Axioms S G o) :
    ∃ M, Built S G o M := by
  obtain ⟨K⟩ := h1 S G o h
  obtain ⟨U, act, cone, vt, vl⟩ := h2 S G o h K
  obtain ⟨Ω, φ, qu, law, nul⟩ := h3 S G o h K U act
  obtain ⟨lor, cyc⟩ := h4 S G o h K U Ω φ act qu law
  obtain ⟨W, cont, eu⟩ := h5 S G o h K U Ω φ act qu law
  have sw := h6 S G o h K U Ω φ act qu law
  let T := raw K U Ω φ
  have pos : Positive [] := ⟨⟨by simp, List.Pairwise.nil⟩, by simp⟩
  have ref : Reflected o [] [] := List.Forall₂.nil
  have norm : ‖(Ω : K.H)‖ = 1 := by
    have e : ⟪K.cls [], K.cls []⟫_ℂ = 1 := (K.inner_cls [] [] [] pos pos ref).trans (h.points.empty _ _)
    rw [qu.vacuum]
    rw [inner_self_eq_norm_sq_to_K] at e
    have e' : ‖K.cls []‖ ^ 2 = 1 := by
      have := congrArg Complex.re e
      simpa [← ofReal_pow] using this
    nlinarith [norm_nonneg (K.cls [])]
  have vt' : ∀ x, T.U.trans x T.Ω = T.Ω := fun x => by change U.trans x Ω = Ω; rw [qu.vacuum, vt]
  have F : Fields T := { law with
    vacuum_norm := norm
    vacuum_trans := vt'
    cyclic := LocalCore.cyclic (T := T) ⟨vt', law.field_trans⟩ cyc }
  have L : Locality T := by
    constructor
    · intro V V' e f g sp
      have := swap_ops F 1 (V, f) (V', g) fun l l' hl hl' => by
        rw [one_mul]; exact (sw l l' (V, f) (V', g) hl hl' sp).1 e
      simpa using this
    · intro V V' e e' f g sp
      have := swap_ops F (-1) (V, f) (V', g) fun l l' hl hl' => by
        rw [neg_one_mul]; exact (sw l l' (V, f) (V', g) hl hl' sp).2 e e'
      refine this.trans (LinearMap.ext fun v => ?_)
      rw [LinearMap.smul_apply, LinearMap.neg_apply, neg_one_smul]
  have t : Trivial T (null G) := ⟨h.refl.null_star, h.rot.null_rot, null_der h.der, nul⟩
  refine ⟨⟨quot t, (null G).mkQ, W⟩, ?_, eu, cont, (null G).mkQ_surjective, fun _ => rfl, (null G).ker_mkQ,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, quot_spaces t ?_, quot_rotations t ⟨o.rot_dim, o.rot_poly⟩,
    quot_fields t F, quot_relativity t ⟨cone, fun A => ?_, lor⟩, quot_locality t L⟩
  · intro k V f hf
    rw [h.points.kernel k V f hf]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change G k x V * _ = W k V (euclid x) * _
    by_cases z : ∏ j, f j (x j) = 0
    · rw [z, mul_zero, mul_zero]
    · have s (j) : x j ∈ tsupport (f j) :=
        subset_tsupport _ (Finset.prod_ne_zero_iff.mp z j (Finset.mem_univ j))
      rw [eu k V x fun i j hij => hf.2 i j hij _ (s i) _ (s j)]
  · exact ⟨labelDim_mono, fun n => labelDim_finite n, label_exists_dim, o.der_dim, o.star_dim⟩
  · change U.lor A Ω = Ω; rw [qu.vacuum, vl]

/-- The choice is always possible: change `P.limit`, keep the lattices and the fields. -/
theorem exists_chosen (P : Programme) (E : Euclid P) :
    ∃ l : Selection P.R → Mixture, Chosen ⟨P.tr, P.R, l⟩ ⟨E.o, E.G⟩ := by
  classical
  exact ⟨fun s => if h : ∃ M, Built s.S (E.G s) (E.o s) M then h.choose else P.limit s,
    fun s h => by change Built _ _ _ (dite _ _ _); rw [dif_pos h]; exact h.choose_spec⟩

/-- What the reconstruction needs from the lattice limit: the leaves of `Chessboard.lean` (`LatticeLeaves`) give it. -/
structure LatticeFacts (P : Programme) (E : Euclid P) : Prop where
  points : PointFunctions P E
  trans : Translations P E
  rot : Rotations P E
  der : Derivatives P E
  refl : ReflectionPositivity P E
  bound : ∀ s, OperatorBound s.S (E.o s)

/-- All closed leaves. -/
structure ClosedLeaves : Prop where
  space : WordSpace
  poincare : PoincareAction
  fields : RealTimeFields
  covariant : CovariantCyclic
  tube : TubeContinuation
  swap : Swap

section nodes
variable {P : Programme} {E : Euclid P}

theorem built (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E) (s : Selection P.R) :
    Built s.S (E.G s) (E.o s) (P.limit s) :=
  ch s (built_of_leaves c.space c.poincare c.fields c.covariant c.tube c.swap
    ⟨l.points s, l.trans s, l.rot s, l.der s, l.refl s, l.bound s⟩)

/-- **Node `Tie`.** -/
theorem tie_of_leaves (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E) : P.Tie where
  euclidean s _ V f hf := (built l c ch s).euclidean _ V f hf
  continues s k V := (built l c ch s).continues k V
  onto s := (built l c ch s).onto
  dim s := (built l c ch s).dim

/-- **Node `FieldOperators`.** -/
theorem fieldOperators_of_leaves (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E) : P.FieldOperators :=
  fun s => ⟨(built l c ch s).spaces, (built l c ch s).fields⟩

/-- **Node `GradedLocality`.** -/
theorem gradedLocality_of_leaves (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E) : P.GradedLocality :=
  fun s _ => (built l c ch s).locality

/-- **Node `LorentzRestored`.** -/
theorem lorentzRestored_of_leaves (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E) : P.LorentzRestored :=
  fun s _ => ⟨(built l c ch s).rotations, (built l c ch s).relativity⟩

/-- **Node `NullFields`.** -/
theorem nullFields_of_leaves (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E) (fr : FreeLimit P E) :
    P.NullFields := fun s n => by
  rw [(built l c ch s).ker]
  exact null_bound l.points fr s n

/-- A field that is zero on test functions of compact support is zero. -/
theorem field_zero {T : Theory} (F : Fields T) (V : T.L) (z : ∀ h : Test, HasCompactSupport h → T.field V h = 0) :
    T.field V = 0 := by
  refine LinearMap.ext fun h => LinearMap.ext fun v => Subtype.ext (norm_le_zero_iff.mp ?_)
  obtain ⟨N, hN⟩ := F.field_bound V
  obtain ⟨C, s, b⟩ := hN 0
  obtain ⟨u, hu, c⟩ := compact_approx h
  have e (t : ℝ) (ht : 0 < t) : T.field V h v = T.field V (h - u t) v := by
    rw [map_sub, z _ (c t ht).1, sub_zero]
  set A := |C| * ‖(T.U.energy (0 + N) v : T.H)‖ with hA
  have A0 : 0 ≤ A := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have near := ((schwartz_withSeminorms ℂ E4 ℂ).tendsto_nhds' u h).mp hu s (ε / (A + 1)) (by positivity)
  obtain ⟨t, h1, ht⟩ := (near.and self_mem_nhdsWithin).exists
  have b1 := b (h - u t) v
  rw [← e t ht] at b1
  simp only [PoincareRep.energy, pow_zero, Module.End.one_apply] at b1
  rw [map_sub_rev] at h1
  rw [lt_div_iff₀ (by positivity)] at h1
  have p0 : 0 ≤ s.sup (schwartzSeminormFamily ℂ E4 ℂ) (h - u t) := apply_nonneg _ _
  rw [zero_add]
  calc _ ≤ _ := b1
    _ ≤ |C| * s.sup (schwartzSeminormFamily ℂ E4 ℂ) (h - u t) * ‖(T.U.energy (0 + N) v : T.H)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) p0) (norm_nonneg _)
    _ = s.sup (schwartzSeminormFamily ℂ E4 ℂ) (h - u t) * A := by rw [hA]; ring
    _ ≤ ε := by nlinarith

/-! ### A label with the field zero is zero -/

theorem field_par {T : Theory} (r : Relativity T) {V : T.L} (z : T.field V = 0) : T.field (T.par V) = 0 := by
  refine LinearMap.ext fun h => LinearMap.ext fun v => ?_
  have e := r.field_lor V (-1) (-1) h h (by ext i j; fin_cases i <;> fin_cases j <;> simp) (fun x => by rw [GoT.lorentz_neg_one])
    ⟨T.U.lor (-1) v, PoincareRep.lor_mem v.2 _⟩
  have two : T.U.lor (-1) (T.U.lor (-1) (v : T.H)) = v := by
    have : T.U.lor (-1) * T.U.lor (-1) = 1 := by rw [← map_mul, neg_mul_neg, one_mul, map_one]
    exact congrArg (fun u : T.H ≃ₗᵢ[ℂ] T.H => u v) this
  rw [z] at e
  simp only [LinearMap.zero_apply, Submodule.coe_zero, map_zero, two] at e
  exact Subtype.ext e.symm

section permute
variable {S : Schwinger} {G : Points} {o : Ops} (h : PointClauses S G o)
include h

/-- Even or odd. -/
def Hom (o : Ops) (V : Label) : Prop := o.par V = V ∨ o.par V = -V

theorem swap_zero {k : ℕ} {i j : Fin k} (ij : i.val + 1 = j.val) {V : Fin k → Label} {x : Fin k → E4}
    (hV : ∀ a, Hom o (V a)) (hx : Function.Injective x) :
    G k (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) = 0 ↔ G k x V = 0 := by
  rcases hV i with e | e
  · rw [h.even k i j ij V x hx e]
  · rcases hV j with e' | e'
    · have := h.even k i j ij (V ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) (hx.comp (Equiv.injective _)) (by simpa using e')
      rw [← this]
      simp only [Function.comp_assoc, ← Equiv.coe_trans, Equiv.swap_swap, Equiv.coe_refl, Function.comp_id]
    · rw [h.odd k i j ij V x hx e e', neg_eq_zero]

theorem perm_zero {k : ℕ} (σ : Equiv.Perm (Fin k)) : ∀ {V : Fin k → Label} {x : Fin k → E4}, (∀ a, Hom o (V a)) →
    Function.Injective x → (G k (x ∘ σ) (V ∘ σ) = 0 ↔ G k x V = 0) := by
  rcases k with _ | n
  · intro V x _ _; rw [Subsingleton.elim (x ∘ σ) x, Subsingleton.elim (V ∘ σ) V]
  · have m : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction m using Submonoid.closure_induction with
    | mem σ hσ => obtain ⟨i, rfl⟩ := hσ; intro V x hV hx; exact swap_zero h (i := i.castSucc) (j := i.succ) (by simp) hV hx
    | one => intro V x _ _; rfl
    | mul σ τ _ _ hσ hτ =>
      intro V x hV hx
      exact (hτ (V := V ∘ σ) (x := x ∘ σ) (fun a => hV _) (hx.comp σ.injective)).trans (hσ hV hx)

/-- If a class `Z` of labels, stable under parity, gives zero at ordered times, it is null. -/
theorem null_of_ordered (Z : Submodule ℂ Label) (hZ : ∀ V ∈ Z, o.par V ∈ Z)
    (z : ∀ k (i : Fin k) (V : Fin k → Label) (x : Fin k → E4), V i ∈ Z → (∀ a b, a < b → x a 0 < x b 0) → G k x V = 0) :
    Z ≤ null G := by
  have pp (V) : o.par (o.par V) = V := by
    rw [Ops.par, ← Module.End.mul_apply, ← map_mul]
    have : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by ext <;> simp
    rw [this]; simp
  -- different times, homogeneous labels
  have s1 (k) (i : Fin k) (V : Fin k → Label) (x : Fin k → E4) (hV : V i ∈ Z) (hom : ∀ a, Hom o (V a))
      (hx : Function.Injective fun a => x a 0) : G k x V = 0 := by
    let σ := Tuple.sort fun a => x a 0
    have mono : StrictMono ((fun a => x a 0) ∘ σ) :=
      (Tuple.monotone_sort fun a => x a 0).strictMono_of_injective (hx.comp σ.injective)
    refine (perm_zero h σ hom fun a b e => hx (by simp only [e])).mp ?_
    exact z k (σ.symm i) _ _ (by simpa using hV) fun a b l => mono l
  -- all labels
  have s2 (k) (i : Fin k) (x : Fin k → E4) (hx : Function.Injective fun a => x a 0) (s : Finset (Fin k)) :
      ∀ V : Fin k → Label, V i ∈ Z → (∀ a ∉ s, Hom o (V a)) → G k x V = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun V hV hom => s1 k i V x hV (fun a => hom a (Finset.not_mem_empty a)) hx
    | insert a s _ ih =>
      intro V hV hom
      have part (W : Label) (hW : Hom o W) (hi : a = i → W ∈ Z) : G k x (Function.update V a W) = 0 := by
        refine ih _ ?_ fun b hb => ?_
        · by_cases e : i = a
          · subst e; rw [Function.update_self]; exact hi rfl
          · rw [Function.update_of_ne e]; exact hV
        · by_cases e : b = a
          · subst e; rw [Function.update_self]; exact hW
          · rw [Function.update_of_ne e]; exact hom b fun m => (Finset.mem_insert.mp m).elim e hb
      have split : V = Function.update V a ((1 / 2 : ℂ) • (V a + o.par (V a)) + (1 / 2 : ℂ) • (V a - o.par (V a))) := by
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]
        norm_num
      rw [split, (G k x).map_update_add, part, part, add_zero]
      · right; rw [map_smul, map_sub, pp, ← smul_neg, neg_sub]
      · rintro rfl; exact Z.smul_mem _ (Z.sub_mem hV (hZ _ hV))
      · left; rw [map_smul, map_add, pp, add_comm]
      · rintro rfl; exact Z.smul_mem _ (Z.add_mem hV (hZ _ hV))
  -- all points
  intro V hV k i V' x hx
  let y (t : ℝ) : Fin k → E4 := fun a => x a + (t * a.val) • e0
  have y0 : y 0 = x := by funext a; simp [y]
  have yc : Continuous y := by fun_prop
  have open' : IsOpen {x : Fin k → E4 | Function.Injective x} := by
    have : {x : Fin k → E4 | Function.Injective x} = ⋂ i, ⋂ j, {x | i ≠ j → x i ≠ x j} := by
      ext x; simp [Function.Injective, not_imp_not]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases e : i = j
    · simp [e]
    · simpa [e] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  have c : ContinuousAt (fun x => G k x (Function.update V' i V)) x :=
    (h.smooth k _).continuousOn.continuousAt (open'.mem_nhds hx)
  have lim : Tendsto (fun t => G k (y t) (Function.update V' i V)) (𝓝[>] 0) (𝓝 (G k x (Function.update V' i V))) := by
    have c' : ContinuousAt (fun x => G k x (Function.update V' i V)) (y 0) := by rw [y0]; exact c
    have := (c'.comp (f := y) yc.continuousAt).tendsto
    simp only [Function.comp, y0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  have time (t a) : y t a 0 = x a 0 + t * a.val := by simp [y, e0]
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a b : Fin k, a ≠ b → y t a 0 ≠ y t b 0 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases ab : a = b
    · exact Eventually.of_forall fun _ h => absurd ab h
    by_cases e : x a 0 = x b 0
    · filter_upwards [self_mem_nhdsWithin] with t ht _
      rw [time, time, e]
      intro q
      have := mul_left_cancel₀ (ne_of_gt ht) (add_left_cancel q)
      exact ab (Fin.ext (by exact_mod_cast this))
    · have : ContinuousAt (fun t : ℝ => (x a 0 + t * a.val) - (x b 0 + t * b.val)) 0 := by fun_prop
      have := this.eventually_ne (by simpa using sub_ne_zero.mpr e)
      filter_upwards [nhdsWithin_le_nhds this] with t ht _
      rw [time, time]
      exact sub_ne_zero.mp ht
  filter_upwards [ev] with t ht
  exact (s2 k i (y t) (fun a b e => by_contra fun n => ht a b n e) Finset.univ _ (by rw [Function.update_self]; exact hV)
    fun a ha => absurd (Finset.mem_univ a) ha).symm

end permute

/-- In a reconstructed theory a label with the field zero is zero. -/
theorem injective_of_built {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} (h : PointClauses S G o) (B : Built S G o M) :
    FieldInjective M.T := by
  intro V z
  obtain ⟨V, rfl⟩ := B.onto V
  let Z : Submodule ℂ Label := LinearMap.ker (M.T.field ∘ₗ M.read)
  have : Z ≤ null G := by
    refine null_of_ordered h Z (fun V hV => ?_) fun k i V' x hV hx => ?_
    · have e : M.T.field (M.read V) = 0 := hV
      have := field_par B.relativity e
      rw [Theory.par, B.rot] at this
      exact this
    · rw [← B.value k V' x hx]
      have c0 : Continues M.T (fun j => M.read (V' j)) fun _ => 0 := by
        refine ⟨differentiableOn_const _, fun f _ => ?_⟩
        have e : (List.ofFn fun j => M.T.field (M.read (V' j)) (f j)).prod = 0 :=
          List.prod_eq_zero ((List.mem_ofFn' _ _).mpr ⟨i, by
            have : M.T.field (M.read (V' i)) = 0 := hV
            simp [this]⟩)
        simp [e]
      exact continues_unique_euclid (B.continues k V') c0 hx
  have m : V ∈ Z := field_zero B.fields _ z
  rw [← LinearMap.mem_ker, B.ker]
  exact this m

/-- The leaf `Charges.MixtureInjective` of the other file, without `EnergyZero` and without the sectors. -/
theorem mixtureInjective_of_leaves (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E) (s : Selection P.R) :
    FieldInjective (P.limit s).T := injective_of_built (l.points s) (built l c ch s)

/-- **Node `FieldsInSectors`.** -/
theorem fieldsInSectors_of_leaves (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (fe : FieldEquations P E) (sf : SectorFreeLimit P) : P.FieldsInSectors := fun s hs D hD => by
  have B := built l c ch s
  filter_upwards [sf s hs D hD, hD.operators] with a lim op
  -- labels whose field in the sector sees only the integral of the test function
  let K : Submodule ℂ Label :=
    { carrier := {V | ∀ h : Test, ∫ x, h x = 0 → (D.F a).field ((P.limit s).read V) h = 0}
      zero_mem' := fun h _ => by simp
      add_mem' := fun {V W} hV hW h i => by rw [map_add, map_add, LinearMap.add_apply, hV h i, hW h i, add_zero]
      smul_mem' := fun c V hV h i => by rw [map_smul, map_smul, LinearMap.smul_apply, hV h i, smul_zero] }
  have le : null (E.G s) ≤ K := fun V hV h _ => by
    rw [← B.ker, LinearMap.mem_ker] at hV
    rw [hV, map_zero, LinearMap.zero_apply]
  have main (V) (hV : V ∈ K) : (P.limit s).read V = 0 := by
    obtain ⟨n, hn⟩ := label_exists_dim V
    obtain ⟨r, T, m, g, h, Γ, -, -, -, -, h0, t, ker⟩ := lim n
    have k1 : finrank ℂ ↥(K ⊓ Label.dim n) ≤ finrank ℂ ↥(freeNull ⊓ Label.dim n) := by
      refine rank_dim (J := Label.dim n) K _ T (fun q W => ∑ b,
        (innerₛₗ ℂ ((D.F a).field ((P.limit s).read (T q W)) (h q b) (D.F a).Ω : (D.F a).H)) ∘ₗ
          (D.F a).U.smooth.subtype ∘ₗ LinearMap.applyₗ (D.F a).Ω ∘ₗ LinearMap.applyₗ (h q b) ∘ₗ (D.F a).field ∘ₗ
            (P.limit s).read ∘ₗ (Label.dim n).subtype ∘ₗ T q) Γ ?_ (fun W V => ?_) fun V hV => ker V (hV V)
      · intro q W V hV
        rw [LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        have := hV (h q b) (h0 q b)
        simp [this]
      · simp only [LinearMap.sum_apply]
        exact t V W
    have k2 := k1.trans (fe s n)
    haveI := labelDim_finite n
    have k3 := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (Label.dim n) le) k2
    have : V ∈ null (E.G s) ⊓ Label.dim n := by rw [k3]; exact ⟨hV, hn⟩
    rw [← LinearMap.mem_ker, B.ker]
    exact this.1
  constructor
  · intro V c e
    obtain ⟨V, rfl⟩ := B.onto V
    refine main V fun h i => LinearMap.ext fun v => ?_
    have := e h v
    rw [i, mul_zero, zero_smul] at this
    exact this
  · intro V z
    obtain ⟨V, rfl⟩ := B.onto V
    have := field_zero op.fields _ z
    exact main V fun h _ => LinearMap.congr_fun this h

end nodes

/-- The six nodes for the given lattices and fields, with `P.limit` replaced by the reconstructed theories. The leaves about `S` do not
mention `P.limit`. The leaf about the sectors does, so it is asked of the new programme. -/
theorem fields_of_leaves {P : Programme} {E : Euclid P} (l : LatticeFacts P E) (c : ClosedLeaves) (fr : FreeLimit P E)
    (fe : FieldEquations P E) (sf : ∀ m, Chosen ⟨P.tr, P.R, m⟩ ⟨E.o, E.G⟩ → SectorFreeLimit ⟨P.tr, P.R, m⟩) :
    ∃ m : Selection P.R → Mixture, let P' : Programme := ⟨P.tr, P.R, m⟩
      P'.Tie ∧ P'.NullFields ∧ P'.FieldOperators ∧ P'.GradedLocality ∧ P'.LorentzRestored ∧ P'.FieldsInSectors := by
  obtain ⟨m, ch⟩ := exists_chosen P E
  have l' : LatticeFacts ⟨P.tr, P.R, m⟩ ⟨E.o, E.G⟩ := ⟨l.points, l.trans, l.rot, l.der, l.refl, l.bound⟩
  exact ⟨m, tie_of_leaves l' c ch, nullFields_of_leaves l' c ch fr, fieldOperators_of_leaves l' c ch,
    gradedLocality_of_leaves l' c ch, lorentzRestored_of_leaves l' c ch, fieldsInSectors_of_leaves l' c ch fe (sf m ch)⟩

end FieldNodes
end LatticeDag
