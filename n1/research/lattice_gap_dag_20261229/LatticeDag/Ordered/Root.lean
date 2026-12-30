import LatticeDag.Ordered.MassZero
import LatticeDag.Renorm
import LatticeDag.Energy

/-!
# The leaves for ordered fields give the leaves for plain fields

One choice of fields: the ordered fields `R`, `z` at the mass of the trajectory and `R0`, `z0` at mass 0, and the plain ones `P.R`, `D.R`, `D.z`. That the plain and the
ordered fields can be chosen together, covariant and for all dimensions, is `OneMap.exists_levels`. The leaves about the small torus stay about plain fields
[`n1/research/small_torus_contacts_20261230`, Theorem 2: there the words of plain and of ordered fields have the same limits as well].
-/

open Filter Topology GoT Function MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 LatticeDag.BoundsSplit LatticeDag.Compact
noncomputable section
namespace LatticeDag.Ordered
open LatticeDag.FieldNodes (Euclid)

variable {P : Programme}

/-- **Data.** The fields of the notes, each ordered by itself, with their scalars: at the mass of the trajectory and at mass 0. The scalars are
averaged over cyclic translations (#1913 §1), so they read a test function modulo the period, as `Lattice.smear` does with the sites of the box. -/
structure Fields (P : Programme) where
  R : Renormalization P.tr
  z : ℕ → ℕ → Label → Test → ℂ
  R0 : Renormalization P.tr
  z0 : ℕ → ℕ → Label → Test → ℂ

/-- The data of the notes at mass zero with the ordered fields. -/
def Fields.notes (o : Fields P) (D : Notes P.tr) : Notes P.tr := swap D (atZero o.R0) o.z0

/-- **Leaf.** Contact is lower: the plain fields `P.R`, `D.R` give on the large torus the same words as the ordered fields `o`, up to an error that tends to 0 with the cutoff at
each fixed period, uniformly in the words. The scalar of `P.R` is the one that `MassComparison` uses.
The labels are in `D.G`, the fields of definite parity, as in the other leaves for the notes' data: outside `D.G` the scalar `D.z` is free, and the statement is false for some choices of it. `near_mean`
carries the result to all labels. The period from which it holds does not depend on the labels: the note has it at each fixed period.
At mass 0 the number `r` of derivatives depends on the labels only; `filledCells_of_ordered` needs this. At mass above 0 it may also depend on the number of fields (`ContactIsLowerN`): the norm of
Products §1, with which Corollary 5 is proved, grows with the length of the word, while at mass 0 each label has its own group (Products §5). The uses fix the word or its length first.
`D` and `o` are chosen together, as the two sets of fields of the notes. The conditions on `D` alone do not give this leaf: change `D.z` at one label, or at the label `k` for the periods below `k`, and
all of `Renorm` still holds, but this leaf fails (attack of 2026-12-30, in Lean).
Source: #1884 (merged through #1896, accepted conditionally on the November estimates), Theorem 3 (12), for supports in separate cells; without cells as here: #1910
Theorem 2, part A (merged, accepted conditionally in #1916). #1884 constructs the plain coefficients from the ordered ones, linearly in the label and covariantly. Mass above 0 (`massive`): Corollary 5 of the
same note (added by #1992, merged; conditional on D01). It does not give `massive` completely; two steps are open on paper: `tiedScalar` against its scalar, uniformly in the test functions, and `ren_bound` at mass `m` with a constant for all periods (review on #1992), and for words of one field #1628, `products.md` §4 (4). Owner: upstream. Closest merged: `plus_contact` in `LatticeGap/Xi/Ensemble.lean`, one identity for the inverse of the overlap operator. -/
structure Contact (D : Notes P.tr) (o : Fields P) : Prop where
  massive : ContactIsLowerN D.G P.R (tiedScalar P.R D) o.R o.z
  zero : ContactIsLower (tr := massless P.tr) D.G D.R D.z (atZero o.R0) o.z0

/-- The six leaves about words on the large torus, for ordered fields. `SeparatedWords` holds for zero vacuum energy, as in the notes: the two premises say this for the
trajectory, the same as in `FieldLeaves.points` and `FieldLeaves.rot`. -/
structure Leaves (X : Xi.Auxiliary P) (D : Notes P.tr) (E : Euclid P) (n : FieldNodes.Names) (o : Fields P) : Prop where
  filled : FilledCellsO (o.notes D)
  reflection : ReflectionPositiveO (o.notes D)
  many : ManyFieldsO (o.notes D)
  mass : MassComparisonO o.R o.z (o.notes D)
  words : Energy.Choice P.tr → Energy.BoxFlux P n → SeparatedWordsO P o.R E
  ward : EuclideanWardO P o.R

/-- The same for plain fields, and `MassZero`, which follows from `mass`. -/
structure PlainLeaves (X : Xi.Auxiliary P) (D : Notes P.tr) (E : Euclid P) (n : FieldNodes.Names) : Prop where
  filled : FilledCells D
  reflection : ReflectionPositive D
  many : FieldNodes.ManyFields D
  mass : MassComparison P.R (tiedScalar P.R D) D
  words : Energy.Choice P.tr → Energy.BoxFlux P n → Xi.SeparatedWords P E
  ward : Xi.EuclideanWard P
  massZero : Xi.MassZero X

theorem vac_zero (P : Programme) (i N : ℕ) : denominator (n := P.tr.size i N) (P.tr.β i N) 0 ≠ 0 :=
  XuGap.actualU2_original_denominator_nonzero
    ⟨P.tr.lattice i N, P.tr.a N, P.tr.a_pos N, P.tr.β i N, P.tr.β_nonneg i N⟩

theorem atZero_eq {tr : Trajectory} {R : Renormalization tr} {S : Renormalization (massless tr)} (h : R.ren = S.ren) : atZero R = S := by
  cases R; cases S; cases h; rfl

/-- **The plain leaves from the ordered ones and the bridge.** -/
theorem plain_of_ordered {X : Xi.Auxiliary P} {D : Notes P.tr} {E : Euclid P} {n : FieldNodes.Names} {o : Fields P} (h : OneMap.Renorm X D) (ha : 0 < D.a₀)
    (b : Contact D o) (t : Leaves X D E n o) : PlainLeaves X D E n := by
  have hC := h.conventions
  have hz : ∀ i N V, D.z i N V 0 = 0 := fun i N V => (hC.linear i N V).map_zero
  have hs := fun i N V (c : ℂ) f => (hC.linear i N V).map_smul c f
  have many : FieldNodes.ManyFields D := manyFields_of_ordered (D := o.notes D) hz b.zero t.many
  have mass : MassComparison P.R (tiedScalar P.R D) D := massComparison_of_ordered (D := o.notes D) b.massive b.zero t.mass
  have m : Near P.tr (Xi.corrA P.R) (corrAO o.R) :=
    near_mean (LatticeMap.vacuumNonzero P) hC.span b.massive (bounded_mass (tiedScalar_smul P.R D hs) hs mass (bounded_many many))
  exact {
    filled := filledCells_of_ordered (D := o.notes D) ha b.zero t.filled
    reflection := reflectionPositive_of_ordered (D := o.notes D) (fun μ V hV => by obtain ⟨S, h1, h2, h3⟩ := hC.orbit V hV; exact h2 _ (h3 μ V h1)) b.zero t.reflection
    many := many
    mass := mass
    words := fun c box => separatedWords_of_ordered m (t.words c box)
    ward := (euclideanWard_iff m).2 t.ward
    massZero := massZero_of_near (atZero_eq h.atZero) (near_massZero (LatticeMap.vacuumNonzero P) (vac_zero P) hC.span (tiedScalar_smul P.R D hs) hs mass (bounded_many many)) }

end LatticeDag.Ordered
