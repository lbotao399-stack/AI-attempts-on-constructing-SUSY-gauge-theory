import LatticeDag.Bounds
import LatticeDag.FieldNodes
import LatticeDag.Seam

/-!
# From many fields to one operator

The bound of one operator (`OperatorBound`) comes from the bound of many fields (`ManyFields`) by the chessboard inequality on the torus.
This step needs no renormalization group. As a statement for every `P` and `E` it is false without further premises: change the sign of the adjoint `E.o.star`.
So all premises are written into the leaf, and it can be proved for every programme.
-/

noncomputable section

open LatticeGap Filter

namespace LatticeDag.FieldNodes

variable {P : Programme}

/-- **Choice, not a theorem.** The adjoint of a label is its reflection in time, modulo labels whose field is 0. -/
def AdjointIsReflection (E : Euclid P) (D : BoundsSplit.Notes P.tr) : Prop :=
  ∀ s V, D.θ 0 V - (E.o s).star V ∈ null (E.G s)

/-- **Leaf.** A product of any number of separated fields is bounded by the product of one factor for each field and one factor
for the volume. The constants depend on the labels, not on the number of fields, their distance `ε` or the period. Small periods do not matter.
The fields are those of the notes, at mass 0 and with the scalar `D.z` subtracted, as in `FilledCells` and `ReflectionPositive`.
For the fields of `P.R` the bound would be useless: `Chessboard` needs it for words that fill the torus, and `MassComparison` compares only words
of a fixed length. The norms have no weight `|x|^a`, as in the note: with a weight the bound would grow when cells are shifted.
`FilledCells` allows any constant for one filled cell, here the power of `1/ε` is the point; there the cutoff does not depend on the word, here it may.
The scalar `D.z` must be the one of the notes, averaged as in Translations §2; Proposition 1 is stated in the limit of the cutoff.
Source: Operators, Proposition 1 (11). Owner: nobody. Closest merged: nothing found. -/
def ManyFields {tr : Trajectory} (D : BoundsSplit.Notes tr) : Prop :=
  ∀ A : Finset Label, (∀ V ∈ A, V ∈ D.G) → ∃ (C : ℝ) (K r : ℕ), ∀ᶠ i in atTop, ∀ (ε : ℝ) (w : BoundsSplit.Word),
    0 < ε → ε ≤ 1 → (∀ p ∈ w, p.1 ∈ A) → BoundsSplit.Inside tr i ε w → w.Pairwise (BoundsSplit.Sep ε) →
    ∀ᶠ N in atTop, ‖BoundsSplit.wordVal D.R D.z i N w‖ ≤
      Real.exp (C * tr.side i ^ 4) * (w.map fun p => C / ε ^ K * (Finset.range (r + 1)).sup (SchwartzMap.seminorm ℂ 0) p.2).prod

/-- **Leaf.** The chessboard inequality on the torus turns the bound of many fields into the bound of one operator. The proof reflects in cells of side
`2 m a₀` for one `m` of `Grid`; the note takes the side `1/2`. The whole argument on the torus is about the fields of the notes at mass 0:
reflection positivity in the limit of the cutoff, translations and `ManyFields`. The reflections in all cell walls need cyclic translations, `SeamTranslation`:
`GridTranslation` and the reflection in the plane 0 are not enough (abstract counterexample in Lean, review of 2026-12-30). It bounds each fixed word, uniformly in the period.
Then `MassComparison` carries the bound of this one word to the fields of `P.R`, and the period goes to infinity.
Source: Operators, Lemma 1 (17), Proposition 2 (18) and Theorem 1 (1); Limits §4. Owner: nobody. Closest merged: `OriginalU05OSContractionScalar851`,
the same iteration of Cauchy and Schwarz for one abstract contraction. In this package `BoundsSplit.bounds_of_leaves` has the step for one cell
(`Chess.one_cell`), not for different words in many cells. -/
def Chessboard (P : Programme) (E : Euclid P) : Prop :=
  ∀ z D, BoundsSplit.Leaves P.R z D → BoundsSplit.SeamTranslation D → AdjointIsReflection E D → PointFunctions P E → Translations P E → ReflectionPositivity P E → ManyFields D →
    ∀ s, OperatorBound s.S (E.o s)

/-- All leaves about the lattice limit that the reconstruction needs. -/
structure LatticeLeaves (P : Programme) (E : Euclid P) (D : BoundsSplit.Notes P.tr) : Prop where
  points : PointFunctions P E
  trans : Translations P E
  rot : Rotations P E
  der : Derivatives P E
  refl : ReflectionPositivity P E
  seam : BoundsSplit.SeamTranslation D.raw
  many : ManyFields D
  chess : Chessboard P E

theorem LatticeLeaves.facts {E : Euclid P} {z D} (l : LatticeLeaves P E D) (b : BoundsSplit.Leaves P.R z D)
    (t : BoundsSplit.ScalarTranslation D) (a : AdjointIsReflection E D) :
    LatticeFacts P E :=
  ⟨l.points, l.trans, l.rot, l.der, l.refl, l.chess z D b (BoundsSplit.seamTranslation_of_raw b.grid l.seam t) a l.points l.trans l.refl l.many⟩

end LatticeDag.FieldNodes
