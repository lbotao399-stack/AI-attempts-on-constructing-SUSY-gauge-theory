import GapAverage.Statements

/-!
# All inputs for the mass gap about the average: statements

In `GapAverageInputs` the clauses `curl`, `rotation_trivial`, `ring` and `condensate` still speak about almost every vacuum sector. Here they speak about the average `T` with the
correlations `G`, as the other clauses do. Then no input speaks about a sector.

**The argument.** By `rank` almost every sector has the same labels modulo null labels as the average. (1) `curl` and `rotation_trivial` are statements about these labels with their
operations, so they pass as they stand. (2) `ring` speaks about labels and about the coefficients `c`, `D` of one expansion. The expansion of the average holds in almost every sector with
the same `c`, `D` (`SectorExpansion` of #1686), so the relation passes too, with one number `ξ` for all sectors. (3) In a sector the vacuum is unique, so the bilinear has a value `v` with
`v² = ξ` (`ValueSquared` of #1686). If `ξ` were zero, then `v = 0` in almost every sector, and the two-point function of the bilinear, which is the average of `v²`, would vanish at all pairs of
points. `condensate` excludes this. The value of `v` itself has the average zero in the notes, so the clause has to be about two bilinears.

On #1686 the relations (`Curl`, `RotationsOnCohomology`, `Ring`, `XiNonzero`) are stated for the limit of the lattice correlations too, that is for the average.

This file has definitions only. No field of the structure is proved in Lean.
-/

noncomputable section
open Complex Filter GoT GoT.Theory LatticeGap LatticeDag.Action
open Paper (Space Field)
open TargetReconstruction (IsNull unit)
open GapFromTarget (CurrentCurl Names Frame InSectors Graded Named SuperYangMillsWithGap)

namespace GapAverage

/-- **The inputs, all about the average.** The clauses down to `rank` are those of `GapAverageInputs`. Every clause after `named` is *open*. -/
structure AllAverageInputs extends TargetReconstruction.AverageInputs where
  names : Names V
  graded : Graded o j d δ (fun α => o.adjointVariation (δ α)) names
  named : Named o G j names z y
  half : InAverage o G fun T => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names T K) → HalfT K
  trace_ne : ¬ IsNull G (∑ μ, names.Θ μ μ)
  expansion : InAverage o G fun T => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names T K) → Nonempty (K.ShortDistance 10 10)
  rank : ∀ n, FullRank o G (names.dim n)
  /-- **The curl of the mirror current is a variation.** On #1686 this, `rotation_trivial` and `ring` follow from the expansion, the multiplet and the leaves `ShortDistanceFrame` and
  `LatticeCharge` (*open*). -/
  curl : InAverage o G fun T => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names T K) → CurrentCurl K
  /-- **Undotted rotations act trivially on the cohomology of `Q̄₋`** (as for `curl`). -/
  rotation_trivial : InAverage o G fun T => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names T K) → RotationTrivial K
  /-- **The ring relation** for the product of two bilinears (as for `curl`). -/
  ring : InAverage o G fun T => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names T K) → ∃ S : K.ShortDistance 6 6, K.RingRelation S
  /-- **The two-point function of the bilinear is not zero** at one pair of points (leaves `TwistedPair`, `NullOnP`, `PeriodicEstimate`, `SameExpansion` of #1686, *open*).
  The order of the times is only a choice; by supersymmetry the function is constant. -/
  condensate : ∃ x : Fin 2 → Space, x 1 3 < x 0 3 ∧ G 2 x (fun _ => j (unit (.bilinear true))) ≠ 0

/-- **The four clauses pass to almost every sector.** With this an `AllAverageInputs` gives a `GapAverageInputs` with the same data. -/
def FourInSectors : Prop :=
  ∀ X : AllAverageInputs,
    (InSectors X.o X.G fun F => ∀ K, Nonempty (Frame X.o X.j X.d X.δ (fun α => X.o.adjointVariation (X.δ α)) X.names F K) → CurrentCurl K) ∧
    (InSectors X.o X.G fun F => ∀ K, Nonempty (Frame X.o X.j X.d X.δ (fun α => X.o.adjointVariation (X.δ α)) X.names F K) → RotationTrivial K) ∧
    (InSectors X.o X.G fun F => ∀ K, Nonempty (Frame X.o X.j X.d X.δ (fun α => X.o.adjointVariation (X.δ α)) X.names F K) → ∃ S : K.ShortDistance 6 6, K.RingRelation S) ∧
    InSectors X.o X.G fun F => ∀ K, Nonempty (Frame X.o X.j X.d X.δ (fun α => X.o.adjointVariation (X.δ α)) X.names F K) → Condensate K

/-- The inputs of `Statements.lean`, with the same data. -/
def AllAverageInputs.toGapAverage (X : AllAverageInputs) (h : FourInSectors) : GapAverageInputs :=
  { X with
    curl := (h X).1
    rotation_trivial := (h X).2.1
    ring := (h X).2.2.1
    condensate := (h X).2.2.2 }

/-- **The root for the mass gap, all inputs about the average.** -/
def GapFromAllAverage : Prop := Nonempty AllAverageInputs → SuperYangMillsWithGap

end GapAverage
