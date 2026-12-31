import LatticeDag.Recover
import CoreEnergy
import LatticeGap.Checks.Tube
import LatticeGap.Nodes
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

namespace LatticeDag

namespace FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-! ## Data -/

/-- Numbers for lists of labels and test functions. -/
abbrev Schwinger (Label : Type) := ∀ k : ℕ, (Fin k → Label) → (Fin k → Test) → ℂ

/-- Operations on labels: the adjoint and an action of `SL2 × SL2`. Each label lies in a finite-dimensional invariant space, and the
action is polynomial. `rot (-1, -1)` is the fermion parity. -/
structure Ops (Label : Type) [AddCommGroup Label] [Module ℂ Label] where
  star : Label →ₛₗ[starRingEnd ℂ] Label
  rot : SL2 × SL2 →* Module.End ℂ Label
  finite : ∀ V, ∃ W : Submodule ℂ Label, FiniteDimensional ℂ W ∧ V ∈ W ∧ ∀ g, ∀ w ∈ W, rot g w ∈ W
  rot_poly : ∀ (V : Label) (ℓ : Label →ₗ[ℂ] ℂ), ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ,
    ∀ A B : SL2, ℓ (rot (A, B) V) =
      p.eval fun i => if i.1 then A.1 i.2.1 i.2.2 else B.1 i.2.1 i.2.2

/-- Fermion parity. -/
def Ops.par (o : Ops Label) : Module.End ℂ Label := o.rot (-1, -1)

/-- Correlation functions at Euclidean points. Only pairwise different points matter. -/
abbrev Points (Label : Type) [AddCommGroup Label] [Module ℂ Label] := ∀ k : ℕ, (Fin k → E4) → MultilinearMap ℂ (fun _ : Fin k => Label) ℂ

/-- The labels that vanish beside all other fields at different points. -/
def null (G : Points Label) : Submodule ℂ Label where
  carrier := {V | ∀ k (i : Fin k) (V' : Fin k → Label) x, Function.Injective x →
    G k x (Function.update V' i V) = 0}
  zero_mem' k i V' x _ := (G k x).map_update_zero V' i
  add_mem' {a b} ha hb k i V' x hx := by rw [(G k x).map_update_add, ha k i V' x hx, hb k i V' x hx, add_zero]
  smul_mem' c a ha k i V' x hx := by rw [(G k x).map_update_smul, ha k i V' x hx, smul_zero]

/-! ### Words -/

/-- A product of smeared fields. Euclidean time increases to the right. -/
abbrev Wd (Label : Type) := List (Label × Test)

/-- The value of a word. -/
def val (S : Schwinger Label) (l : Wd Label) : ℂ := S l.length (fun j => (l.get j).1) fun j => (l.get j).2

/-- The unit vector of time. -/
def e0 : E4 := EuclideanSpace.single 0 1

/-- The reflection at time zero. -/
def flip (x : E4) : E4 := x - (2 * x 0) • e0

/-- Compact supports, one after the other in time. -/
def Ordered (l : Wd Label) : Prop :=
  (∀ p ∈ l, HasCompactSupport p.2) ∧
    l.Pairwise fun p q => ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, x 0 < y 0

/-- An ordered word at positive times. -/
def Positive (l : Wd Label) : Prop := Ordered l ∧ ∀ p ∈ l, ∀ x ∈ tsupport p.2, 0 < x 0

/-- `l'` is the reflected word: adjoint labels, complex conjugate functions, reversed order. -/
def Reflected (o : Ops Label) (l l' : Wd Label) : Prop :=
  List.Forall₂ (fun p q => q.1 = o.star p.1 ∧ ∀ x, q.2 (flip x) = conj (p.2 x)) l l'.reverse

/-- `l'` is the word `l` translated by `y`. -/
def Moved (y : E4) (l l' : Wd Label) : Prop :=
  List.Forall₂ (fun p q => q.1 = p.1 ∧ ∀ x, q.2 (x + y) = p.2 x) l l'

/-- `l'` is the word `l` turned by the Euclidean rotation `(A, B)`. -/
def Turned (o : Ops Label) (A B : SL2) (l l' : Wd Label) : Prop :=
  List.Forall₂ (fun p q => q.1 = o.rot (A, B) p.1 ∧
    ∀ x x', euc x' = A.1 * euc x * B.1ᵀ → q.2 x' = p.2 x) l l'

/-- `Σ c̄ᵢ dⱼ S(F'ᵢ Gⱼ)`. If `F'` are the reflected words this is an inner product. -/
def form (S : Schwinger Label) {n m : ℕ} (c : Fin n → ℂ) (d : Fin m → ℂ) (F' : Fin n → Wd Label) (G : Fin m → Wd Label) : ℂ :=
  ∑ i, ∑ j, conj (c i) * d j * val S (F' i ++ G j)

/-! ## The Euclidean clauses -/

/-- The limit functional has smooth functions as kernels, away from coinciding points. Neighbours can be exchanged with
the sign of the statistics. [Operators, Lemma 2 (b) with (24), (25)] -/
structure PointClauses (S : Schwinger Label) (G : Points Label) (o : Ops Label) : Prop where
  empty : ∀ V f, S 0 V f = 1
  smooth : ∀ k V, ContDiffOn ℝ ∞ (fun x => G k x V) {x | Function.Injective x}
  kernel : ∀ k V f, TimeOrdered f → S k V f = ∫ x : Fin k → E4, G k x V * ∏ j, f j (x j)
  even : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ V x, Function.Injective x → o.par (V i) = V i →
    G k (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) = G k x V
  odd : ∀ k (i j : Fin k), i.val + 1 = j.val → ∀ V x, Function.Injective x → o.par (V i) = -V i →
    o.par (V j) = -V j → G k (x ∘ Equiv.swap i j) (V ∘ Equiv.swap i j) = -G k x V

/-- The functions do not change under a common translation. [Translations note (1)] -/
def TranslationClause (G : Points Label) : Prop :=
  ∀ k (y : E4) x V, Function.Injective x → G k (fun j => x j + y) V = G k x V

/-- The functions are covariant under `Spin(4)`. The last clause is the relation of the rotations with the adjoint. Without
it an inner symmetry could be hidden in `rot`, and the boosts would not be unitary.
[Symmetry, Theorem 2 (b); Symmetry §9; Operators §6 (a)] -/
structure RotationClauses (G : Points Label) (o : Ops Label) : Prop where
  covariant : ∀ k (A B : SL2), A.1 ∈ unitaryGroup (Fin 2) ℂ → B.1 ∈ unitaryGroup (Fin 2) ℂ →
    ∀ x x' : Fin k → E4, Function.Injective x → (∀ j, euc (x' j) = A.1 * euc (x j) * B.1ᵀ) →
    ∀ V, G k x' (fun j => o.rot (A, B) (V j)) = G k x V
  null_rot : ∀ g, ∀ V ∈ null G, o.rot g V ∈ null G
  star_rot : ∀ A B A' B' : SL2, A'.1 = B.1.map conj → B'.1 = A.1.map conj →
    ∀ V, o.star (o.rot (A, B) V) - o.rot (A', B') (o.star V) ∈ null G

/-- Reflection positivity, reality, and a bound for large translations in time. `positive` is about a real part, so `real` and
`star_star` (the reflection squares to one) are needed to make the form Hermitian.
[Limits, Theorem in §1 and §5 (11); Translations note (10); Operators §1 for the map `θ` of labels] -/
structure ReflectionClauses (S : Schwinger Label) (G : Points Label) (o : Ops Label) : Prop where
  positive : ∀ n (c : Fin n → ℂ) (F F' : Fin n → Wd Label), (∀ i, Positive (F i)) →
    (∀ i, Reflected o (F i) (F' i)) → 0 ≤ (form S c c F' F).re
  real : ∀ l l', Ordered l → Reflected o l l' → val S l' = conj (val S l)
  bounded : ∀ F F' (Ft : ℝ → Wd Label), Positive F → Reflected o F F' → (∀ t ≥ 0, Moved (t • e0) F (Ft t)) →
    ∃ C : ℝ, ∀ t ≥ 0, ‖val S (F' ++ Ft t)‖ ≤ C
  null_star : ∀ V ∈ null G, o.star V ∈ null G
  star_star : ∀ V, o.star (o.star V) - V ∈ null G

/-- One field near time zero is one operator between states at the distance `ε` from it, and its norm grows at most like a
power of `1/ε`. The words `E` are the states `F` moved by `ε`, and reflected for the bra. [Operators, Theorem 1 (1)] -/
def OperatorBound (S : Schwinger Label) (o : Ops Label) : Prop :=
  ∀ V, ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ ε, 0 < ε → ε ≤ 1 → ∀ h : Test, HasCompactSupport h →
    (∀ x ∈ tsupport h, |x 0| ≤ ε / 2) →
    ∀ n m (c : Fin n → ℂ) (d : Fin m → ℂ) (F F' E : Fin n → Wd Label) (K K' E' : Fin m → Wd Label),
      (∀ i, Positive (F i) ∧ Reflected o (F i) (F' i) ∧ ∃ L, Moved (ε • e0) (F i) L ∧ Reflected o L (E i)) →
      (∀ j, Positive (K j) ∧ Reflected o (K j) (K' j) ∧ Moved (ε • e0) (K j) (E' j)) →
      ‖form S c d E fun j => (V, h) :: E' j‖ ≤ C / ε ^ N * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h *
        √(form S c c F' F).re * √(form S d d K' K).re

/-- All Euclidean clauses. -/
structure Axioms (S : Schwinger Label) (G : Points Label) (o : Ops Label) : Prop where
  points : PointClauses S G o
  trans : TranslationClause G
  rot : RotationClauses G o
  refl : ReflectionClauses S G o
  bound : OperatorBound S o

/-! ## Closed leaves: from Euclidean functions to operators -/

/-- The Hilbert space of the classes of words at positive times. -/
structure Space (S : Schwinger Label) (o : Ops Label) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  cls : Wd Label → H
  inner_cls : ∀ F F' K, Positive F → Positive K → Reflected o F F' → ⟪cls F, cls K⟫_ℂ = val S (F' ++ K)
  dense : Dense (Submodule.span ℂ (cls '' {F | Positive F}) : Set H)

attribute [instance] Space.normed Space.inner Space.complete

/-- **Leaf.** The Hilbert space exists. Source: Operators §1; Generation §1. Owner: upstream's U05. Closest merged:
`originalU05OSCompletion851` completes any positive form; the form on words with real coefficients of `val S` is missing. Short. -/
def WordSpace (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop := ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → Nonempty (Space S o)

/-- `cosh (z/2) + sinh (z/2) σ_k`: a boost for real `z`, a rotation for imaginary `z`. -/
def boost (k : Fin 3) (z : ℂ) : M2 := Complex.cosh (z / 2) • 1 + Complex.sinh (z / 2) • pauli k.succ

/-- The representation is the one given by the words. Translations in space and rotations of space move the words.
Translations in time and boosts are continued from Euclidean motions. This determines `U`. -/
structure Acts {S : Schwinger Label} {o : Ops Label} (K : Space S o) (U : PoincareRep K.H) : Prop where
  space : ∀ (y : E4) F F', y 0 = 0 → Positive F → Moved y F F' → U.trans y (K.cls F) = K.cls F'
  time : ∀ F (Ft : ℝ → Wd Label), Positive F → (∀ t ≥ 0, Moved (t • e0) F (Ft t)) →
    ∃ u : ℂ → K.H, ContinuousOn u {z | 0 ≤ z.im} ∧ DifferentiableOn ℂ u {z | 0 < z.im} ∧
      (∀ t : ℝ, u t = U.trans (t • e0) (K.cls F)) ∧ ∀ t : ℝ, 0 ≤ t → u (t * I) = K.cls (Ft t)
  spin : ∀ (A A' : SL2) F F', A.1 ∈ unitaryGroup (Fin 2) ℂ → A'.1 = A.1.map conj → Positive F →
    Turned o A A' F F' → U.lor A (K.cls F) = K.cls F'
  boosts : ∀ (k : Fin 3) (A B B' : ℝ → SL2) F (Ft : ℝ → Wd Label), (∀ t : ℝ, (A t).1 = boost k t) →
    (∀ t : ℝ, (B t).1 = boost k (t * I) ∧ (B' t).1 = (B t).1ᵀ) → Positive F →
    (∀ t, Turned o (B t) (B' t) F (Ft t)) →
    ∃ δ > 0, ∃ u : ℂ → K.H, DifferentiableOn ℂ u {z | |z.im| < δ} ∧
      (∀ t : ℝ, u t = U.lor (A t) (K.cls F)) ∧ ∀ t : ℝ, |t| < δ → Positive (Ft t) ∧ u (t * I) = K.cls (Ft t)

/-- **Leaf.** The Poincaré group acts, the vacuum is invariant and the spectrum lies in the forward cone.
Source: Generation, Corollary 2; Forward cone, Theorem 2; Symmetry, Theorem 4 (b). Owner: upstream's U05 and U06. Closest merged: `originalU05ConeBandsAssemble851` and
`originalRNMultiplierRep851`; they take the cone bands and the multiplier as hypotheses, and have no Euclidean rotations. The notes get the cone
from the charges. From `Rotations` it also follows by the standard argument (Osterwalder and Schrader; Klein and Landau). -/
def PoincareAction (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ K : Space S o, ∃ U : PoincareRep K.H, Acts K U ∧ U.SpectrumIn forwardCone ∧
    (∀ x, U.trans x (K.cls []) = K.cls []) ∧ ∀ A, U.lor A (K.cls []) = K.cls []

/-- `φ` are the real-time fields given by the words: the matrix element of a field at the time `z` is holomorphic near
the real axis, and at `z = iτ` it is the Euclidean function with the field inserted at `τ`. This fixes `φ` only on vectors of words and
for compact supports. Together with the bounds in `FieldLaws` it determines `φ`, so the leaves about `φ` assume both. -/
structure Quantized {S : Schwinger Label} {o : Ops Label} (K : Space S o) (U : PoincareRep K.H) (Ω : U.smooth)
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
@[reducible] def raw {S : Schwinger Label} {o : Ops Label} (K : Space S o) (U : PoincareRep K.H) (Ω : U.smooth)
    (φ : Label →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ U.smooth) : Theory where
  H := K.H
  U := U
  Ω := Ω
  L := Label
  dim := fun _ => ⊤
  field := φ
  der := 0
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
  field_trans : ∀ V y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : T.U.smooth,
    T.U.trans y (T.field V h v) =
      (T.field V h' ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H)

/-- **Leaf.** The fields are operators at real time with energy bounds, and null labels have the field zero.
Source: Operators, Theorems 1 and 2 (1)-(5). Owner: nobody for these fields. Closest merged: `originalU06ActualSmear_adjoint851`, the adjoint of smears of one
bounded observable. -/
def RealTimeFields (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H), Acts K U →
    ∃ Ω φ, Quantized K U Ω φ ∧ FieldLaws (raw K U Ω φ) ∧ ∀ V ∈ null G, φ V = 0

/-- **Leaf.** The Lorentz group moves the fields, and local fields create a dense set in the norm. `LocalCore.cyclic` of upstream gives density for
all powers of the energy.
Source: Operators, Theorem 3 (a) (6) and (c). Owner: nobody. Closest merged: `originalRNMultiplierRep851`, no fields. -/
def CovariantCyclic (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Acts K U → Quantized K U Ω φ →
    FieldLaws (raw K U Ω φ) →
    (∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj → (∀ x, h' (lorentz A x) = h x) → ∀ v : U.smooth,
      U.lor A (φ V h v) = (φ (o.rot (A, A') V) h' ⟨U.lor A v, PoincareRep.lor_mem v.2 A⟩ : K.H)) ∧
    LocalCore.Total U (raw K U Ω φ).localVectors

/-- **Leaf.** Vacuum expectation values continue to the tube, with the Euclidean functions at Euclidean points.
Source: Operators §6 (26) and Theorem 3 (c). Owner: nobody. Closest merged: `LatticeGap.continues_unique` (ours), uniqueness only. -/
def TubeContinuation (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Acts K U → Quantized K U Ω φ →
    FieldLaws (raw K U Ω φ) →
    ∃ W : ∀ k : ℕ, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → ℂ,
      (∀ k V, Continues (raw K U Ω φ) V (W k V)) ∧
      ∀ k V (x : Fin k → E4), (∀ i j, i < j → x i 0 < x j 0) → W k V (euclid x) = G k x V

/-- **Leaf.** Two neighbours at spacelike distance can be exchanged in vacuum expectation values. This is the argument of Bargmann, Hall
and Wightman with the points of Jost. The two functions need not have compact support, by the energy bounds.
Source: Operators, Theorem 3 (b) with the set (27). Owner: nobody. Closest merged: `actualRNGraphLaw_local`; it assumes commutation of the
bounded operators before the limit. -/
def Swap (Label : Type) [AddCommGroup Label] [Module ℂ Label] : Prop :=
  ∀ (S : Schwinger Label) (G : Points Label) (o : Ops Label), Axioms S G o → ∀ (K : Space S o) (U : PoincareRep K.H) Ω φ, Acts K U → Quantized K U Ω φ →
    FieldLaws (raw K U Ω φ) →
    ∀ (l l' : Wd Label) (p q : Label × Test), (∀ x ∈ l, HasCompactSupport x.2) → (∀ x ∈ l', HasCompactSupport x.2) →
      Spacelike p.2 q.2 →
      (o.par p.1 = p.1 → vev (raw K U Ω φ) (l ++ p :: q :: l') = vev (raw K U Ω φ) (l ++ q :: p :: l')) ∧
      (o.par p.1 = -p.1 → o.par q.1 = -q.1 →
        vev (raw K U Ω φ) (l ++ p :: q :: l') = -vev (raw K U Ω φ) (l ++ q :: p :: l'))

/-! ### Kernels -/

section kernel

set_option linter.unnecessarySeqFocus false

variable {S : Schwinger Label} {G : Points Label} {o : Ops Label} (h : PointClauses S G o)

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

end kernel

theorem flip_zero (x : E4) : flip x 0 = -x 0 := by simp [flip, e0]; ring

theorem flip_flip (x : E4) : flip (flip x) = x := by
  ext μ
  by_cases h : μ = 0 <;> simp [flip, e0, h] <;> ring

theorem flip_continuous : Continuous flip := by unfold flip; fun_prop

theorem tsupport_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : Y → ℂ) {u : X → Y}
    (hu : Continuous u) : tsupport (f ∘ u) ⊆ u ⁻¹' tsupport f :=
  closure_minimal (fun _ hx => subset_tsupport f hx) ((isClosed_tsupport f).preimage hu)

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

end FieldNodes

end LatticeDag
