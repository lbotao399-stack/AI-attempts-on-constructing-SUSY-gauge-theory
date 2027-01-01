import GapFromTarget.FluxInputs
import TargetReconstruction.Statements.AverageInputs

/-!
# The inputs for the mass gap, four of them about the average: statements

In `GapFluxInputs` all clauses that serve only the gap speak about almost every vacuum sector. The estimates of the notes are about the average, the limit of the lattice
correlations. Here the clauses `half`, `trace_ne` and `expansion` speak about the average `T` with the correlations `G`, and `interaction` and the
vacuum energy are those of `TargetReconstruction.AverageInputs`, which are about `G` too. `curl`, `rotation_trivial`, `ring` and `condensate` keep the text of `GapFluxInputs`.

**What is new: `rank`.** An equation between fields passes from the average to almost every sector. An inequality does not: a field that is not zero in the average can be zero in a
sector. `rank` excludes this for labels. It is a statement about two-point functions of the average and says that in the limit of short distance they still see all labels that are not null. This
is the content of the leaf `SectorFreeLimit` of #1686; the idea to test the rank by two-point functions that settle is that of the `overlap_sector_*` packages (#2176, #2220).

**The argument.** (1) By `rank` the two-point functions that settle converge in almost every sector to the same limits, and the rank of a matrix cannot go up in a limit. So a label with
the field zero in the sector is null for `G`. (2) So the sectors and the average have the same labels modulo null labels. `half` and `trace_ne` are statements about these labels. (3) The
remainder of `expansion` is an estimate of matrix elements between vectors. It holds beside all vectors of the average, so also beside those that a set of sectors selects, and
with countably many vectors, labels and points it holds in almost every sector (`SectorExpansion` of #1686).

This file has definitions only. No field of the structure is proved in Lean.
-/

noncomputable section
open Complex Filter GoT GoT.Theory LatticeGap LatticeDag.Action
open Paper (Space Field)
open TargetReconstruction (Ops Points IsNull Wightman Regular Continues Settles)
open GapFromTarget (CurrentCurl Names Frame InSectors Graded Named SuperYangMillsWithGap)
open scoped Topology

namespace GapAverage

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- `p` holds for the theory of the average: for each theory that `Reconstruction` gives for `G`. Its vacuum need not be unique. -/
def InAverage (o : Ops V) (G : Points V) (p : TargetReconstruction.Theory V → Prop) : Prop :=
  ∀ T : TargetReconstruction.Theory V, Wightman o T → Regular T → Continues T G → (∀ v, IsNull G v → ∀ f, T.field v f = 0) → p T

/-- **The two-point functions see all labels in `D` that are not null.** The two-point functions of `n` labels `u q i` with the labels `m q v`, `v ∈ D`, settle at linear functionals `l i`,
and the common kernel of these has at most the dimension of a space `E` of null labels. The labels `u q i`, the maps `m q` and the test functions depend on `q`, so they contain all
normalizations and the scale. In the notes `l` is the two-point function of the free theory. -/
def FullRank (o : Ops V) (G : Points V) (D : Submodule ℂ V) : Prop :=
  ∃ (n : ℕ) (u : ℕ → Fin n → V) (m : ℕ → D →ₗ[ℂ] D) (g h : ℕ → Fin n → TargetReconstruction.Test) (l : Fin n → D →ₗ[ℂ] ℂ) (E : Submodule ℂ D),
    (∀ i v, Settles o G (fun q => [(u q i, g q i), ((m q v : V), h q i)]) (l i v)) ∧
    (∀ v ∈ E, IsNull G (v : V)) ∧ Module.finrank ℂ (⨅ i, LinearMap.ker (l i) : Submodule ℂ D) ≤ Module.finrank ℂ E

/-- **The inputs.** `V` are the labels of all local fields of the notes, without the identity. Every clause after `named` is *open*. The leaves are those of #1686. -/
structure GapAverageInputs extends TargetReconstruction.AverageInputs where
  names : Names V
  graded : Graded o j d δ (fun α => o.adjointVariation (δ α)) names
  named : Named o G j names z y
  /-- **The multiplet of the supercurrent with its coefficients**, for one chirality: equations between fields of the average (leaf `HalfMultiplet`). -/
  half : InAverage o G fun T => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names T K) → HalfT K
  /-- **The trace of the stress tensor is not a null label** (leaf `RunningWitness`). -/
  trace_ne : ¬ IsNull G (∑ μ, names.Θ μ μ)
  /-- **Expansion at short distance** for two fields of dimension at most 5, in the average (leaf `ExpansionBound`). -/
  expansion : InAverage o G fun T => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names T K) → Nonempty (K.ShortDistance 10 10)
  /-- **Labels do not become null in the sectors** (leaf `SectorFreeLimit`). -/
  rank : ∀ n, FullRank o G (names.dim n)
  curl : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names F K) → CurrentCurl K
  rotation_trivial : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names F K) → RotationTrivial K
  ring : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names F K) → ∃ S : K.ShortDistance 6 6, K.RingRelation S
  condensate : InSectors o G fun F => ∀ K, Nonempty (Frame o j d δ (fun α => o.adjointVariation (δ α)) names F K) → Condensate K

/-- **The root for the mass gap from the average.** -/
def GapFromAverage : Prop := Nonempty GapAverageInputs → SuperYangMillsWithGap

end GapAverage
